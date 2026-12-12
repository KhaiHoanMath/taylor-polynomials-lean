import TaylorGalois.PrescribeGalois

/-!
# Independence from preceding segments

At a given endpoint a permutation on the active roots can be lifted
while fixing all earlier roots and every other segment at that endpoint.
-/

noncomputable section
namespace TaylorGalois.Prescription
open Polynomial Filter Topology Finset Equiv Specialization

variable {a : ℕ → ℚ} {B : Set ℕ} {ε : ℕ → ℝ} {n u : ℕ}

def previous (a : ℕ → ℚ) (n : ℕ) (i : Fin n) (z : Qbar) : Prop :=
  ∃ r s : ℕ, r+2 ≤ s ∧ s ≤ n+1 ∧ (r,s) ≠ (i.val,n+1) ∧ Root (segment a r (s-r)) z

def omitted (i : Fin n) (u : ℕ) : ℚ := if i.val = 0 then -(u:ℚ) else 0

theorem root_old {r s : ℕ} (hr : r < s) (hs : s ≤ n) {z : Qbar}
    (hz : Root (segment a r (s-r)) z) : Root (oldProduct a n) z := by
  rw [Root,oldProduct,Polynomial.map_mul,eval_mul]
  apply mul_eq_zero_of_left
  rw [Polynomial.map_prod,eval_prod]
  apply prod_eq_zero (mem_range.mpr (Nat.lt_succ_of_le hs))
  rw [Polynomial.map_prod,eval_prod]
  exact prod_eq_zero (mem_range.mpr hr) hz

theorem isolated_segment (h : SwapsAt a n u) (i : Fin n) :
    Isolated (segment a i.val (n+1-i.val)) (omitted i u) (previous a n i) := by
  intro x y hx hx' hy hy'
  have e (z : Qbar) (hz : z ≠ (omitted i u:Qbar)) (hi : i.val = 0) : z ≠ -(u:Qbar) := by
    simpa [omitted,hi] using hz
  obtain ⟨φ,hφ⟩ := h i x y ⟨hx,e _ hx'⟩ ⟨hy,e _ hy'⟩
  refine ⟨φ,?_,?_⟩
  · intro z hz
    by_cases h₀ : i.val = 0 → z ≠ -(u:Qbar)
    · simpa using hφ (some i) z ⟨hz,h₀⟩
    push Not at h₀
    have hzx : z ≠ x := fun he => e _ hx' h₀.1 (he.symm.trans h₀.2)
    have hzy : z ≠ y := fun he => e _ hy' h₀.1 (he.symm.trans h₀.2)
    rw [swap_apply_of_ne_of_ne hzx hzy,h₀.2,map_neg,map_natCast]
  · rintro z ⟨r,s,hr,hs,hne,hz⟩
    by_cases hsn : s = n+1
    · subst s
      let j : Fin n := ⟨r,by omega⟩
      have hji : some j ≠ some i := by
        intro e
        exact hne (Prod.ext (congrArg Fin.val (Option.some.inj e)) rfl)
      by_cases h₀ : r = 0 → z ≠ -(u:Qbar)
      · exact (hφ (some j) z ⟨hz,h₀⟩).trans (if_neg hji)
      push Not at h₀
      rw [h₀.2,map_neg,map_natCast]
    exact (hφ none z (root_old (by omega : r < s) (by omega : s ≤ n) hz)).trans
      (if_neg (by simp))

namespace SwapRealization
variable {u : ℕ → ℕ}

theorem ratios (h : SwapRealization B ε a u) (j : ℕ) :
    4 * (a j : ℝ) * (a (j+2) : ℝ) < (a (j+1) : ℝ)^2 := by
  have h' := (h.bounds (j+2) (by omega)).2.2
  simp only [Nat.add_sub_cancel,show j+2-1 = j+1 by omega] at h'
  exact_mod_cast h'

theorem separable (h : SwapRealization B ε a u) (r d : ℕ) : (segment a r d).Separable := by
  rw [← separable_map (algebraMap ℚ ℝ),map_segment]
  exact (Hutchinson.segment_roots (fun j => by exact_mod_cast h.pos j) h.ratios r d).2.2.1

theorem degree (h : SwapRealization B ε a u) (r d : ℕ) : (segment a r d).natDegree = d :=
  degree_segment (h.pos _).ne'

theorem zero_not_root (h : SwapRealization B ε a u) (r d : ℕ) :
    ¬ (segment a r d).IsRoot 0 := by
  rw [IsRoot.def,← coeff_zero_eq_eval_zero,coeff_segment,if_pos (Nat.zero_le _),Nat.add_zero]
  exact (h.pos r).ne'

theorem isolated (h : SwapRealization B ε a u) (i : Fin n) :
    Isolated (segment a i.val (n+1-i.val)) (omitted i (u n)) (previous a n i) :=
  isolated_segment (h.swaps n (by have := i.isLt;omega)) i

theorem proper_isolated (h : SwapRealization B ε a u) (r d : ℕ) (hr : 0 < r) (hd : 2 ≤ d) :
    ∃ S : Qbar → Prop, Isolated (segment a r d) 0 S := by
  let i : Fin (r+d-1) := ⟨r,by omega⟩
  have hi := h.isolated i
  have hr' : i.val ≠ 0 := hr.ne'
  rw [omitted,if_neg hr',show r+d-1+1-i.val = d by dsimp [i];omega] at hi
  exact ⟨_,hi⟩

theorem full_isolated (h : SwapRealization B ε a u) (hn : 2 ≤ n) :
    ∃ S : Qbar → Prop, Isolated (trunc a n) (-(u (n-1):ℚ)) S := by
  let i : Fin (n-1) := ⟨0,by omega⟩
  have hi := h.isolated i
  rw [omitted,if_pos (show i.val = 0 from rfl),show n-1+1-i.val = n by dsimp [i];omega] at hi
  exact ⟨_,hi⟩

theorem ordinary_isolated (h : SwapRealization B ε a u) (hn : 2 ≤ n) (hB : n=2 ∨ n ∈ B) :
    ∃ S : Qbar → Prop, Isolated (trunc a n) 0 S := by
  have ho : ¬ exceptionalIndex B (n-1+1) := by
    rw [Nat.sub_add_cancel (by omega)]
    rintro ⟨he,hne⟩
    exact hne (hB.resolve_left (by omega))
  simpa only [h.free (n-1) (by omega) ho,Nat.cast_zero,neg_zero] using h.full_isolated hn

theorem proper_symmetric (h : SwapRealization B ε a u) (r d : ℕ) (hr : 0 < r) (hd : 2 ≤ d) :
    (Gal.galActionHom (segment a r d) Qbar).range = ⊤ := by
  obtain ⟨_,hi⟩ := h.proper_isolated r d hr hd
  exact hi.symmetric (h.zero_not_root _ _)

theorem ordinary_symmetric (h : SwapRealization B ε a u) (hn : 2 ≤ n) (hB : n=2 ∨ n ∈ B) :
    (Gal.galActionHom (trunc a n) Qbar).range = ⊤ := by
  obtain ⟨_,hi⟩ := h.ordinary_isolated hn hB
  exact hi.symmetric (h.zero_not_root _ _)

theorem ordinary_irreducible (h : SwapRealization B ε a u) (hn : 2 ≤ n) (hB : n=2 ∨ n ∈ B) :
    Irreducible (trunc a n) := by
  obtain ⟨_,hi⟩ := h.ordinary_isolated hn hB
  exact hi.irreducible (h.zero_not_root _ _) (h.separable _ _) (by rw [trunc,h.degree];omega)

theorem proper_irreducible (h : SwapRealization B ε a u) (r d : ℕ) (hr : 0 < r) (hd : 0 < d) :
    Irreducible (segment a r d) := by
  by_cases h₁ : d = 1
  · apply Polynomial.irreducible_of_degree_eq_one
    rw [degree_eq_natDegree (ne_zero_of_natDegree_gt (n:=0) (by rw [h.degree];omega)),
      h.degree,h₁]
    rfl
  obtain ⟨_,hi⟩ := h.proper_isolated r d hr (by omega)
  exact hi.irreducible (h.zero_not_root _ _) (h.separable _ _) (by rw [h.degree];exact hd)

end SwapRealization
end TaylorGalois.Prescription
