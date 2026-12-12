import Mathlib.GroupTheory.GroupAction.MultipleTransitivity
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Orbital counts for a permutation with two cycles

Consider an invariant directed relation on a transitive permutation
group. On each of the two cycles, the number of neighbours in either
cycle is constant. The incoming and outgoing counts agree. This gives
a numerical orthogonality relation between different partitions,
proved here by counting edges between their two first parts.
-/

open Equiv Equiv.Perm MulAction Finset
open scoped Classical Pointwise

namespace TaylorGalois.Orbital
noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α] {G : Subgroup (Perm α)}
  {R : α → α → Prop} {s t : Finset α} {σ : Perm α} {n : ℕ}

/-- A directed relation invariant under the permutation group. -/
def Invariant (G : Subgroup (Perm α)) (R : α → α → Prop) : Prop :=
  ∀ σ ∈ G, ∀ x y, R (σ x) (σ y) ↔ R x y

omit [Fintype α] [DecidableEq α] in
theorem Invariant.flip (h : Invariant G R) : Invariant G (Function.swap R) :=
  fun σ hσ x y ↦ h σ hσ y x

/-- Number of outgoing neighbours of x lying in s. -/
def out (R : α → α → Prop) (s : Finset α) (x : α) : ℕ :=
  ∑ y ∈ s, if R x y then 1 else 0

omit [Fintype α] [DecidableEq α] in
theorem out_card (R : α → α → Prop) (s : Finset α) (x : α) :
    out R s x = (s.filter (R x)).card := by simp [out]

omit [Fintype α] [DecidableEq α] in
theorem out_le (R : α → α → Prop) (s : Finset α) (x : α) :
    out R s x ≤ s.card := by rw [out_card]; exact card_filter_le _ _

omit [Fintype α] [DecidableEq α] in
theorem out_pos {x y : α} (hy : y ∈ s) (hxy : R x y) : 0 < out R s x := by
  rw [out_card]
  exact card_pos.mpr ⟨y, mem_filter.mpr ⟨hy,hxy⟩⟩

omit [Fintype α] [DecidableEq α] in
theorem out_lt {x y : α} (hy : y ∈ s) (hxy : ¬ R x y) : out R s x < s.card := by
  rw [out_card]
  apply card_lt_card
  refine ⟨filter_subset _ _, fun h ↦ hxy ?_⟩
  exact (mem_filter.mp (h hy)).2

theorem out_add (R : α → α → Prop) (s : Finset α) (x : α) :
    out R s x + out R sᶜ x = out R univ x :=
  sum_add_sum_compl s (fun y ↦ if R x y then 1 else 0)

omit [Fintype α] [DecidableEq α] in
theorem sum_flip (R : α → α → Prop) (s t : Finset α) :
    ∑ x ∈ t, out R s x = ∑ y ∈ s, out (Function.swap R) t y := by
  unfold out
  rw [sum_comm]

omit [Fintype α] [DecidableEq α] in
private theorem out_move (h : Invariant G R) (hσ : σ ∈ G)
    (hs : ∀ y, σ y ∈ s ↔ y ∈ s) (x : α) : out R s x = out R s (σ x) := by
  apply sum_equiv σ (fun y ↦ (hs y).symm)
  intro y _
  simp only [h σ hσ]

omit [Fintype α] [DecidableEq α] in
/-- All points of one cycle see the same number of neighbours in any
invariant set of that permutation. -/
theorem out_uniform (h : Invariant G R) (hσ : σ ∈ G)
    (hs : ∀ y, σ y ∈ s ↔ y ∈ s) (ht : σ.IsCycleOn t)
    {x y : α} (hx : x ∈ t) (hy : y ∈ t) : out R s x = out R s y := by
  obtain ⟨k, _, rfl⟩ := ht.exists_pow_eq hx hy
  have he (z : α) (k : ℕ) : (σ^k) z ∈ s ↔ z ∈ s := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Perm.mul_apply, hs, ih]
  exact out_move h (G.pow_mem hσ k) (fun z ↦ he z k) x

omit [Fintype α] [DecidableEq α] in
private theorem out_balanced (R : α → α → Prop) {x : α} (hx : x ∈ s)
    (ho : ∀ y ∈ s, out R s y = out R s x)
    (hi : ∀ y ∈ s, out (Function.swap R) s y = out (Function.swap R) s x) :
    out R s x = out (Function.swap R) s x := by
  apply Nat.eq_of_mul_eq_mul_left (card_pos.mpr ⟨x,hx⟩ : 0 < s.card)
  have ho' : ∑ y ∈ s, out R s y = s.card * out R s x := by
    rw [sum_congr rfl ho, sum_const, smul_eq_mul]
  have hi' : ∑ y ∈ s, out (Function.swap R) s y = s.card * out (Function.swap R) s x := by
    rw [sum_congr rfl hi, sum_const, smul_eq_mul]
  rw [← ho', ← hi', sum_flip]

omit [DecidableEq α] in
private theorem out_univ [IsPretransitive G α] (h : Invariant G R) (x : α) :
    out R univ x = out (Function.swap R) univ x := by
  apply out_balanced R (mem_univ x)
  · intro y _
    obtain ⟨g, hg⟩ := exists_smul_eq G y x
    subst x
    exact out_move h g.property (by simp) y
  · intro y _
    obtain ⟨g, hg⟩ := exists_smul_eq G y x
    subst x
    exact out_move h.flip g.property (by simp) y

omit [Fintype α] [DecidableEq α] in
private theorem out_cycle (h : Invariant G R) (hσ : σ ∈ G) (hs : σ.IsCycleOn s)
    {x : α} (hx : x ∈ s) : out R s x = out (Function.swap R) s x := by
  apply out_balanced R hx
  · exact fun _ hy ↦ out_uniform h hσ (fun _ ↦ hs.apply_mem_iff) hs hy hx
  · exact fun _ hy ↦ out_uniform h.flip hσ (fun _ ↦ hs.apply_mem_iff) hs hy hx

theorem out_eq_in [IsPretransitive G α] (h : Invariant G R) (hσ : σ ∈ G)
    (hs : σ.IsCycleOn s) (ht : σ.IsCycleOn (sᶜ : Finset α)) (x : α) :
    out R s x = out (Function.swap R) s x := by
  by_cases hx : x ∈ s
  · exact out_cycle h hσ hs hx
  apply Nat.add_right_cancel (m := out R sᶜ x)
  rw [out_add, out_cycle h hσ ht (mem_compl.mpr hx), out_add, out_univ h]


/-- A cut records the two constant cross-valencies and equality with the
corresponding incoming counts. -/
structure Cut (R : α → α → Prop) (s : Finset α) (a b : ℕ) : Prop where
  outside : ∀ x ∈ sᶜ, out R s x = a
  inside : ∀ x ∈ s, out R sᶜ x = b
  balanced : ∀ x, out R s x = out (Function.swap R) s x
  balanced' : ∀ x, out R sᶜ x = out (Function.swap R) sᶜ x

variable {a b c e : ℕ}

theorem exists_cut [IsPretransitive G α] (h : Invariant G R) (hσ : σ ∈ G)
    (hs : σ.IsCycleOn s) (ht : σ.IsCycleOn (sᶜ : Finset α))
    (hs' : s.Nonempty) (ht' : sᶜ.Nonempty) : ∃ a b : ℕ, Cut R s a b := by
  obtain ⟨x,hx⟩ := hs'
  obtain ⟨y,hy⟩ := ht'
  refine ⟨out R s y, out R sᶜ x, ?_, ?_, out_eq_in h hσ hs ht, ?_⟩
  · exact fun z hz ↦ out_uniform h hσ (fun _ ↦ hs.apply_mem_iff) ht hz hy
  · exact fun z hz ↦ out_uniform h hσ (fun _ ↦ ht.apply_mem_iff) hs hz hx
  · exact out_eq_in h hσ ht (by rw [compl_compl]; exact hs)

theorem Cut.degree (h : Cut R s a b) (hn : Nat.card α = n) :
    n * a = s.card * (a+b) := by
  have hi : ∑ x ∈ s, out (Function.swap R) sᶜ x = s.card * b := by
    rw [sum_congr rfl (fun x hx ↦ (h.balanced' x).symm.trans (h.inside x hx)), sum_const,
      smul_eq_mul]
  have ho : ∑ x ∈ sᶜ, out R s x = sᶜ.card * a := by
    rw [sum_congr rfl h.outside, sum_const, smul_eq_mul]
  rw [← hn, Nat.card_eq_fintype_card, ← card_add_card_compl s, Nat.add_mul, Nat.mul_add,
    ← ho, sum_flip, hi]

private theorem Cut.count (h : Cut R s a b) (t : Finset α) :
    (∑ x ∈ t, out R s x) + (t ∩ s).card * (a+b)
      = t.card * a + ∑ x ∈ t ∩ s, out R univ x := by
  have hpoint (x : α) (hx : x ∈ t) :
      out R s x + (if x ∈ s then a+b else 0)
        = a + (if x ∈ s then out R univ x else 0) := by
    by_cases hx' : x ∈ s
    · rw [if_pos hx', if_pos hx', ← out_add R s, h.inside x hx']
      omega
    · rw [if_neg hx', if_neg hx', h.outside x (mem_compl.mpr hx')]
  have he : t.filter (fun x ↦ x ∈ s) = t ∩ s := by ext; simp
  have hh := sum_congr rfl hpoint
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, he,
    sum_const, sum_const, smul_eq_mul, smul_eq_mul] at hh
  exact hh

private theorem cross_aux {j l I d f : ℕ}
    (hn₁ : n * a = j * d) (hn₂ : n * c = l * f)
    (h : I*d + j*c = I*f + l*a) (hne : d ≠ f) : n ∣ j*l := by
  have e : n*I = j*l := by
    zify at hn₁ hn₂ h hne ⊢
    have hh : ((n:ℤ)*I - j*l)*(d-f) = 0 := by
      linear_combination (n:ℤ) * h - j * hn₂ + l * hn₁
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (sub_ne_zero.mpr hne))
  exact ⟨I,e.symm⟩

/-- If the sums of cross-valencies are different, the two subsets meet
in exactly the expected size for independent sets. In particular the
product of their sizes is divisible by the degree. -/
theorem Cut.orthogonal (h : Cut R s a b) (h' : Cut R t c e) (hn : Nat.card α = n)
    (hne : a+b ≠ c+e) : n ∣ s.card * t.card := by
  have hs := h.count t
  have ht := h'.count s
  have he : ∑ x ∈ t, out R s x = ∑ y ∈ s, out R t y := by
    rw [sum_flip]
    exact sum_congr rfl fun x _ ↦ (h'.balanced x).symm
  rw [inter_comm t s, he] at hs
  apply cross_aux (I := (s ∩ t).card) (h.degree hn) (h'.degree hn) _ hne
  omega


/-- A primitive group moves every ordered pair across any nontrivial cut,
in at least one of the two directions. Indeed, partition points by their
membership in all translates of the cut. -/
theorem separates [IsPreprimitive G α] (hs : s.Nonempty) (ht : sᶜ.Nonempty)
    {x y : α} (hxy : x ≠ y) :
    ∃ g : G, (g • x ∈ s ∧ g • y ∈ sᶜ) ∨ (g • x ∈ sᶜ ∧ g • y ∈ s) := by
  let B : Set α := {z | ∀ g : G, g • x ∈ s ↔ g • z ∈ s}
  have hblock : IsBlock G B := by
    apply isBlock_iff_smul_eq_of_mem.mpr
    intro g z hz hgz
    have key (h : G) : h • x ∈ s ↔ (h*g) • x ∈ s := by
      rw [hgz h, hz (h*g), mul_smul]
    ext w
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    constructor
    · intro hw h
      have hh := (key h).trans (hw (h*g))
      simpa only [mul_smul, smul_inv_smul] using hh
    · intro hw h
      have hh := (key (h*g⁻¹)).symm.trans (hw (h*g⁻¹))
      simpa only [inv_mul_cancel_right, mul_smul, smul_inv_smul] using hh
  rcases IsPreprimitive.isTrivialBlock_of_isBlock hblock with hsub|hu
  · by_contra h
    apply hxy
    apply hsub (show x ∈ B from fun _ ↦ Iff.rfl)
    intro g
    have hh := not_exists.mp h g
    simp only [mem_compl] at hh
    tauto
  · obtain ⟨z,hz⟩ := hs
    obtain ⟨w,hw⟩ := ht
    have hz' : z ∈ B := hu.symm ▸ Set.mem_univ _
    have hw' : w ∈ B := hu.symm ▸ Set.mem_univ _
    have hh := (hz' 1).symm.trans (hw' 1)
    rw [one_smul, one_smul] at hh
    exact (mem_compl.mp hw (hh.mp hz)).elim

/-- The directed orbital of an ordered pair. -/
def orbitRel (G : Subgroup (Perm α)) (x y z w : α) : Prop :=
  ∃ g : G, g • x = z ∧ g • y = w

omit [Fintype α] [DecidableEq α] in
theorem invariant_orbitRel (G : Subgroup (Perm α)) (x y : α) :
    Invariant G (orbitRel G x y) := by
  intro σ hσ z w
  let g : G := ⟨σ,hσ⟩
  change orbitRel G x y (g • z) (g • w) ↔ orbitRel G x y z w
  constructor
  · rintro ⟨h,hx,hy⟩
    exact ⟨g⁻¹*h, by rw [mul_smul, hx, inv_smul_smul], by rw [mul_smul, hy, inv_smul_smul]⟩
  · rintro ⟨h,hx,hy⟩
    exact ⟨g*h, by rw [mul_smul, hx], by rw [mul_smul, hy]⟩

/-- For a proper, nondiagonal orbital, the sum of the two cross-valencies
is strictly between zero and the degree. -/
theorem Cut.bounds [IsPreprimitive G α] {x y z w : α}
    (h : Cut (orbitRel G x y) s a b) (hs : s.Nonempty) (ht : sᶜ.Nonempty)
    (hxy : x ≠ y) (hzw : z ≠ w) (hm : ¬ orbitRel G x y z w) (hn : Nat.card α = n) :
    0 < a+b ∧ a+b < n := by
  have hcard := card_add_card_compl s
  rw [← Nat.card_eq_fintype_card, hn] at hcard
  constructor
  · obtain ⟨g,hg⟩ := separates (G := G) hs ht hxy
    have hg' : orbitRel G x y (g • x) (g • y) := ⟨g,rfl,rfl⟩
    rcases hg with ⟨hu,hv⟩|⟨hu,hv⟩
    · have hd := out_pos hv hg'
      rw [h.inside _ hu] at hd
      omega
    · have hd := out_pos hv hg'
      rw [h.outside _ hu] at hd
      omega
  · obtain ⟨g,hg⟩ := separates (G := G) hs ht hzw
    have hg' : ¬ orbitRel G x y (g • z) (g • w) :=
      mt ((invariant_orbitRel G x y g.val g.property z w).mp) hm
    rcases hg with ⟨hu,hv⟩|⟨hu,hv⟩
    · have hd := out_lt hv hg'
      rw [h.inside _ hu] at hd
      have he := out_le (orbitRel G x y) s (g • w)
      rw [h.outside _ hv] at he
      omega
    · have hd := out_lt hv hg'
      rw [h.outside _ hu] at hd
      have he := out_le (orbitRel G x y) sᶜ (g • w)
      rw [h.inside _ hv] at he
      omega

end
end TaylorGalois.Orbital

