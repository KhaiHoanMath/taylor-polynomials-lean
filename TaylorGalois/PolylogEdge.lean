import TaylorGalois.Reciprocal

/-!
# A two-slope test with an exceptional coefficient of arbitrary order

For each supporting line we use the first index minimizing the weighted
coefficient valuation. In a product the term at the sum of these indices
has no cancellation. This gives a constraint on all products of
coefficients from complementary factors, including the four corners
needed below. No coprimality on the second slope is needed.
-/

open Polynomial Finset
namespace TaylorGalois.Polylog
open Reciprocal

variable {K : Type*} [Field K] (v : DiscreteOrder K) {f g h : K[X]}

private def weight (m t : ℤ) (g : K[X]) (i : ℕ) : ℤ :=
  m * v.val (g.coeff i) + t * i

private theorem first_min (m t : ℤ) (hg : g ≠ 0) :
    ∃ i, g.coeff i ≠ 0 ∧ ∀ x, g.coeff x ≠ 0 →
      weight v m t g i ≤ weight v m t g x ∧
      (weight v m t g i = weight v m t g x → i ≤ x) := by
  classical
  let w := weight v m t g
  obtain ⟨a,ha,hmin⟩ := exists_min_image g.support w (support_nonempty.mpr hg)
  let s := g.support.filter (fun x => w x = w a)
  obtain ⟨i,hi,hle⟩ := exists_min_image s id ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩
  obtain ⟨hi,he⟩ := mem_filter.mp hi
  refine ⟨i,mem_support_iff.mp hi,fun x hx => ?_⟩
  have hx' := mem_support_iff.mpr hx
  exact ⟨he.le.trans (hmin x hx'),fun h => hle x (mem_filter.mpr ⟨hx', h.symm.trans he⟩)⟩

theorem lower_pairs {m t r : ℤ} (hm : 0 < m)
    (hl : ∀ z, (g*h).coeff z ≠ 0 → r ≤ m * v.val ((g*h).coeff z) + t * z)
    {a b : ℕ} (ha : g.coeff a ≠ 0) (hb : h.coeff b ≠ 0) :
    r ≤ m * v.val (g.coeff a) + t * a + (m * v.val (h.coeff b) + t * b) := by
  obtain ⟨i,hi,hg⟩ := first_min v m t (show g ≠ 0 from fun e => ha (by simp [e]))
  obtain ⟨j,hj,hh⟩ := first_min v m t (show h ≠ 0 from fun e => hb (by simp [e]))
  let u : ℕ × ℕ → K := fun z => g.coeff z.1 * h.coeff z.2
  have hc := v.sum_exact (s := antidiagonal (i+j)) (u := u) (a := (i,j))
    (mem_antidiagonal.mpr rfl) (mul_ne_zero hi hj) (by
      rintro ⟨x,y⟩ hxy hne hcz
      have e : x+y = i+j := mem_antidiagonal.mp hxy
      obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp hcz
      obtain ⟨h₁,h₂⟩ := hg x hx
      obtain ⟨h₃,h₄⟩ := hh y hy
      have lt : weight v m t g i + weight v m t h j <
          weight v m t g x + weight v m t h y := by
        by_contra! hn
        have hix := h₂ (by omega)
        have hjy := h₄ (by omega)
        exact hne (Prod.ext (by dsimp; omega) (by dsimp; omega))
      change v.val (g.coeff i * h.coeff j) < v.val (g.coeff x * h.coeff y)
      rw [v.mul hi hj, v.mul hx hy]
      have eq : t * ((x:ℤ)+y) = t * ((i:ℤ)+j) := by
        rw [← Nat.cast_add, ← Nat.cast_add, e]
      unfold weight at lt
      apply lt_of_mul_lt_mul_left _ hm.le
      linarith only [lt,eq])
  have hn : (g*h).coeff (i+j) ≠ 0 := by rw [coeff_mul]; exact hc.1
  have hs : v.val ((g*h).coeff (i+j)) = v.val (g.coeff i) + v.val (h.coeff j) := by
    rw [coeff_mul]; exact hc.2.trans (v.mul hi hj)
  have ht := hl _ hn
  rw [hs, Nat.cast_add] at ht
  apply le_trans (b := weight v m t g i + weight v m t h j) _ (add_le_add (hg a ha).1 (hh b hb).1)
  unfold weight
  linarith only [ht]

private theorem small_pair {p k : ℕ}
    (hp : (g*h).coeff p ≠ 0) (he : v.val ((g*h).coeff p) = -(k:ℤ)) :
    ∃ i j, i+j=p ∧ g.coeff i ≠ 0 ∧ h.coeff j ≠ 0 ∧
      v.val (g.coeff i) + v.val (h.coeff j) ≤ -(k:ℤ) := by
  rw [coeff_mul] at hp he
  by_contra! hc
  have hlow := v.sum_lower (m := -(k:ℤ)+1)
    (s := antidiagonal p) (u := fun z : ℕ × ℕ => g.coeff z.1 * h.coeff z.2) (by
      rintro ⟨i,j⟩ hij hne
      obtain ⟨hi,hj⟩ := mul_ne_zero_iff.mp hne
      change -(k:ℤ)+1 ≤ v.val (g.coeff i * h.coeff j)
      rw [v.mul hi hj]
      exact show -(k:ℤ) < v.val (g.coeff i) + v.val (h.coeff j) from hc i j (mem_antidiagonal.mp hij) hi hj) hp
  exact absurd (he ▸ hlow) (by omega : ¬ -(k:ℤ)+1 ≤ -(k:ℤ))

/-- A unit at each endpoint, one coefficient of order minus k, and all
remaining coefficients integral. -/
structure Edge (f : K[X]) (p k : ℕ) : Prop where
  constant_ne : f.coeff 0 ≠ 0
  constant_val : v.val (f.coeff 0) = 0
  leading_val : v.val f.leadingCoeff = 0
  special_ne : f.coeff p ≠ 0
  special_val : v.val (f.coeff p) = -(k:ℤ)
  integral : ∀ i : ℕ, i ≠ p → f.coeff i ≠ 0 → 0 ≤ v.val (f.coeff i)


variable {v} {n p k : ℕ}

private theorem left_zero (he : Edge v (g*h) p k)
    (hp : p.Prime) (hk : 0 < k) (hl : k < p) (hd : g.natDegree < p)
    {i j : ℕ} (hij : i+j=p) (hi : g.coeff i ≠ 0) (hj : h.coeff j ≠ 0)
    (hu : v.val (g.coeff i) + v.val (h.coeff j) ≤ -(k:ℤ)) : i = 0 := by
  have hpos : 0 < (p:ℤ) := by exact_mod_cast hp.pos
  have bound : ∀ z, (g*h).coeff z ≠ 0 →
      0 ≤ (p:ℤ) * v.val ((g*h).coeff z) + (k:ℤ) * z := by
    intro z hz
    by_cases hzp : z = p
    · rw [hzp, he.special_val]
      exact le_of_eq (by ring)
    exact add_nonneg (mul_nonneg hpos.le (he.integral z hzp hz)) (by positivity)
  have h₀ := he.constant_ne
  have hc := he.constant_val
  rw [show (g*h).coeff 0 = g.coeff 0 * h.coeff 0 by simp [coeff_mul]] at h₀ hc
  obtain ⟨hg, hh⟩ := mul_ne_zero_iff.mp h₀
  rw [v.mul hg hh] at hc
  have h₁ := lower_pairs v hpos bound hi hh
  have h₂ := lower_pairs v hpos bound hg hj
  have h₃ := mul_le_mul_of_nonneg_left hu hpos.le
  have h₄ : (k:ℤ) * (i+j : ℤ) = (k:ℤ)*p := by rw [← Nat.cast_add,hij]
  have h₅ := congrArg (fun z : ℤ => (p:ℤ) * z) hc
  have hdiv : p ∣ k*i := by
    apply Int.natCast_dvd_natCast.mp
    refine ⟨-(v.val (g.coeff i) + v.val (h.coeff 0)), ?_⟩
    rw [Nat.cast_mul]
    simp only [Nat.cast_zero, mul_zero, add_zero] at h₁ h₂
    linarith only [h₁,h₂,h₃,h₄,h₅]
  exact Nat.eq_zero_of_dvd_of_lt ((hp.dvd_mul.mp hdiv).resolve_left
    (Nat.not_dvd_of_pos_of_lt hk hl)) ((le_natDegree_of_ne_zero hi).trans_lt hd)

/-- The right edge controls the degree of every factor too small to
contain the left edge. -/
theorem Edge.dvd_small_factor (he : Edge v (g*h) p k)
    (hn : (g*h).natDegree = n) (hp : p.Prime) (hk : 0 < k) (hl : k < p)
    (hpn : p < n) (hd : g.natDegree < p) : n-p ∣ k*g.natDegree := by
  obtain ⟨i,j,hij,hi,hj,hu⟩ := small_pair v he.special_ne he.special_val
  have hi0 := left_zero he hp hk hl hd hij hi hj hu
  subst i
  rw [zero_add] at hij
  subst j
  let m : ℤ := (n:ℤ) - p
  have hpos : 0 < m := by unfold m; omega
  have bound : ∀ z, (g*h).coeff z ≠ 0 →
      -(k:ℤ)*n ≤ m * v.val ((g*h).coeff z) + (-(k:ℤ)) * z := by
    intro z hz
    by_cases hzp : z=p
    · rw [hzp, he.special_val]; unfold m; exact le_of_eq (by ring)
    have hzn : (z:ℤ) ≤ n := by exact_mod_cast (le_natDegree_of_ne_zero hz).trans_eq hn
    exact le_add_of_nonneg_of_le (mul_nonneg hpos.le (he.integral z hzp hz))
      (mul_le_mul_of_nonpos_left hzn (by omega))
  have hg : g ≠ 0 := fun e => hi (by simp [e])
  have hh : h ≠ 0 := fun e => hj (by simp [e])
  have hg' := leadingCoeff_ne_zero.mpr hg
  have hh' := leadingCoeff_ne_zero.mpr hh
  have hc := he.leading_val
  rw [leadingCoeff_mul, v.mul hg' hh'] at hc
  rw [← coeff_natDegree] at hg' hh'
  rw [← coeff_natDegree (p:=g), ← coeff_natDegree (p:=h)] at hc
  have h₁ := lower_pairs v hpos bound hi hh'
  have h₂ := lower_pairs v hpos bound hg' hj
  have h₃ := mul_le_mul_of_nonneg_left hu hpos.le
  rw [natDegree_mul hg hh] at hn
  have h₄ : (k:ℤ) * (g.natDegree + h.natDegree : ℤ) = (k:ℤ)*n := by
    rw [← Nat.cast_add,hn]
  have h₅ := congrArg (fun z : ℤ => m * z) hc
  apply Int.natCast_dvd_natCast.mp
  refine ⟨v.val (g.coeff g.natDegree) - v.val (g.coeff 0), ?_⟩
  rw [Nat.cast_mul,Nat.cast_sub hpn.le]
  simp only [m,Nat.cast_zero,mul_zero,add_zero] at h₁ h₂ h₃ h₅
  linarith only [h₁,h₂,h₃,h₄,h₅]

end TaylorGalois.Polylog
