import TaylorGalois.PrescribeStageAction

/-!
# Carrying out all the choices

The sequence is obtained from the basic recursion with the additional
Morse conditions. A choice of u = 0 means no root is excluded. Otherwise
the root −u is prescribed.
-/

noncomputable section
namespace TaylorGalois.Prescription
open Polynomial Filter Topology Finset Equiv
open TaylorGalois.Hutchinson.Morse Specialization

variable {a : ℕ → ℚ} {B : Set ℕ} {ε : ℕ → ℝ} {n : ℕ}

private theorem first_stage (ha : a 0 ≠ 0) : Stage 1 a := by
  have he (i : Fin 1) : i.val = 0 := by omega
  refine ⟨⟨?_,fun _ _ _ _ _ => Subsingleton.elim ..⟩,?_,fun i j h =>
    (h (Subsingleton.elim i j)).elim⟩
  · intro i x _
    simp [old,reversal,derivative_mul,ha]
  · intro i
    let g := nextRow a 1 i
    have hd : g.natDegree = 2 := by
      unfold g nextRow
      rw [he,reversal_degree ha]
    have hne : g.derivative ≠ 0 := derivative_ne_zero.mpr (by omega)
    have hc : g.derivative.roots.card = 1 := by
      rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots,natDegree_derivative,hd]
    obtain ⟨v,hv⟩ := Multiset.card_eq_one.mp hc
    change IsMorse g
    refine ⟨hd.ge,by omega,by rw [hv];simp,?_⟩
    intro x y hx hy _
    rw [← mem_roots hne,hv,Multiset.mem_singleton] at hx hy
    exact hx.trans hy.symm

def exceptionalIndex (B : Set ℕ) (n : ℕ) := 3 ≤ n ∧ n ∉ B

def SwappingStep (B : Set ℕ) (d : ℕ) (a : ℕ → ℚ) : Prop :=
  ∀ n, d = n+1 → Stage n a → ∃ u : ℕ,
    (¬ exceptionalIndex B d → u = 0) ∧
    (exceptionalIndex B d → 0 < u ∧ (trunc a d).IsRoot (-(u:ℚ))) ∧ SwapsAt a n u

theorem swapping_step (B : Set ℕ) : Step (SwappingStep B) := by
  classical
  intro d hd a ha η hη
  cases d with
  | zero => omega
  | succ n =>
    by_cases hs : Stage n a
    · obtain ⟨t,ht,ht',he⟩ := stage_choice (by omega) ha hs (exceptionalIndex B (n+1)) hη
      refine ⟨t,ht,ht',fun c hac hc m hm _ => ?_⟩
      have hm' : m = n := by omega
      subst m
      exact he c hac hc
    · obtain ⟨t,ht,ht',_⟩ := prime_choice ha hη
      refine ⟨t,ht,ht',fun c hac hc m hm hs' => ?_⟩
      have hm' : m = n := by omega
      subst m
      exact (hs ((stage_agree hac).mp hs')).elim

/-- The raw output before identifying the finite Galois groups. -/
structure SwapRealization (B : Set ℕ) (ε : ℕ → ℝ) (a : ℕ → ℚ) (u : ℕ → ℕ) : Prop where
  start : a 0 = 1 ∧ a 1 = 1
  pos : ∀ i, 0 < a i
  bounds : ∀ d, 2 ≤ d → Bounds ε d a
  stages : ∀ n, 1 ≤ n → Stage n a
  free : ∀ n, 1 ≤ n → ¬ exceptionalIndex B (n+1) → u n = 0
  pointed : ∀ n, 1 ≤ n → exceptionalIndex B (n+1) →
    0 < u n ∧ (trunc a (n+1)).IsRoot (-(u n:ℚ))
  swaps : ∀ n, 1 ≤ n → SwapsAt a n (u n)

theorem realize_swaps (B : Set ℕ) {ε : ℕ → ℝ} (hε : ∀ n, 2 ≤ n → 0 < ε n) :
    ∃ a : ℕ → ℚ, ∃ u : ℕ → ℕ, SwapRealization B ε a u := by
  classical
  obtain ⟨a,h₀,h₁,ha,h⟩ := construct (stage_step (swapping_step B)) hε
  have hs (n : ℕ) (hn : 1 ≤ n) : Stage n a := by
    by_cases hne : n = 1
    · exact hne.symm ▸ first_stage (ha 0).ne'
    exact (h n (by omega)).2.2
  have hu (n : ℕ) (hn : 1 ≤ n) := (h (n+1) (by omega)).2.1 n rfl (hs n hn)
  choose! u hfree hpt hswap using hu
  exact ⟨a,u,⟨h₀,h₁⟩,ha,fun d hd => (h d hd).1,hs,hfree,hpt,hswap⟩

end TaylorGalois.Prescription
