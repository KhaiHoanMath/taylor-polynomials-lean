import TaylorGalois.AutomaticTransitive
import TaylorGalois.AutomaticSupportPower
import Mathlib.Logic.Relation

/-!
# Recurrent states of a finite stochastic matrix

Reachability is defined by positive matrix powers. A recurrent state is a
state in a closed communicating class: every state it reaches can return.
Every state reaches such a class. The transient-state indicator is a
nonnegative superharmonic vector and is strictly decreased by one common
positive power.
-/

open Filter Topology Finset
open scoped Classical Matrix

noncomputable section
namespace TaylorGalois.Automatic

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

def Reaches (P : Matrix σ σ ℝ) (i j : σ) : Prop :=
  ∃ n : ℕ, 0 < (P ^ n) i j

def Recurrent (P : Matrix σ σ ℝ) (i : σ) : Prop :=
  ∀ j, Reaches P i j → Reaches P j i

theorem reaches_refl (P : Matrix σ σ ℝ) (i : σ) : Reaches P i i := by
  exact ⟨0, by simp⟩

theorem reaches_trans {P : Matrix σ σ ℝ} (hP : Stochastic P)
    {i j k : σ} (hij : Reaches P i j) (hjk : Reaches P j k) : Reaches P i k := by
  obtain ⟨m, hm⟩ := hij
  obtain ⟨n, hn⟩ := hjk
  refine ⟨m+n, ?_⟩
  rw [pow_add]
  exact (mul_pos_iff (hP.pow m).1 (hP.pow n).1 i k).mpr ⟨j, hm, hn⟩

/-- Positive-power reachability is exactly finite directed-path
reachability in the positive-entry graph. -/
theorem reaches_iff_reflTransGen {P : Matrix σ σ ℝ} (hP : Stochastic P) (i j : σ) :
    Reaches P i j ↔ Relation.ReflTransGen (fun a b => 0 < P a b) i j := by
  constructor
  · rintro ⟨n, hn⟩
    induction n generalizing j with
    | zero =>
      have he : i = j := by
        by_contra h
        simp [Matrix.one_apply, h] at hn
      subst j
      exact Relation.ReflTransGen.refl
    | succ n ih =>
      rw [pow_succ, mul_pos_iff (hP.pow n).1 hP.1] at hn
      obtain ⟨k, hk, hkj⟩ := hn
      exact (ih k hk).tail hkj
  · intro h
    induction h with
    | refl => exact reaches_refl P i
    | tail _ hkj ih =>
      exact reaches_trans hP ih ⟨1, by simpa using hkj⟩

theorem recurrent_of_reaches {P : Matrix σ σ ℝ} (hP : Stochastic P)
    {i j : σ} (hi : Recurrent P i) (hij : Reaches P i j) : Recurrent P j := by
  intro k hjk
  exact reaches_trans hP (hi k (reaches_trans hP hij hjk)) hij

def reachableSet (P : Matrix σ σ ℝ) (i : σ) : Finset σ :=
  univ.filter (Reaches P i)

@[simp] theorem mem_reachableSet (P : Matrix σ σ ℝ) (i j : σ) :
    j ∈ reachableSet P i ↔ Reaches P i j := by simp [reachableSet]

/-- A minimal reachable set is a closed communicating class. -/
theorem exists_recurrent_reachable {P : Matrix σ σ ℝ} (hP : Stochastic P) (i : σ) :
    ∃ j, Reaches P i j ∧ Recurrent P j := by
  have hS : (reachableSet P i).Nonempty :=
    ⟨i, (mem_reachableSet P i i).mpr (reaches_refl P i)⟩
  obtain ⟨j, hj, hmin⟩ := (reachableSet P i).exists_min_image
    (fun k => (reachableSet P k).card) hS
  have hij := (mem_reachableSet P i j).mp hj
  refine ⟨j, hij, ?_⟩
  intro k hjk
  have hsub : reachableSet P k ⊆ reachableSet P j := by
    intro l hl
    exact (mem_reachableSet P j l).mpr
      (reaches_trans hP hjk ((mem_reachableSet P k l).mp hl))
  have hcard := hmin k ((mem_reachableSet P i k).mpr (reaches_trans hP hij hjk))
  have he := eq_of_subset_of_card_le hsub hcard
  have hjj : j ∈ reachableSet P j := (mem_reachableSet P j j).mpr (reaches_refl P j)
  rw [← he] at hjj
  exact (mem_reachableSet P k j).mp hjj

/-- The indicator of states outside closed communicating classes. -/
def transient (P : Matrix σ σ ℝ) (i : σ) : ℝ := if Recurrent P i then 0 else 1

theorem transient_nonneg (P : Matrix σ σ ℝ) (i : σ) : 0 ≤ transient P i := by
  unfold transient
  split_ifs <;> norm_num

theorem transient_le_one (P : Matrix σ σ ℝ) (i : σ) : transient P i ≤ 1 := by
  unfold transient
  split_ifs <;> norm_num

theorem recurrent_pow_mulVec_transient {P : Matrix σ σ ℝ} (hP : Stochastic P)
    {i : σ} (hi : Recurrent P i) (n : ℕ) : (P ^ n *ᵥ transient P) i = 0 := by
  apply sum_eq_zero
  intro j _
  by_cases hp : 0 < (P ^ n) i j
  · have hj := recurrent_of_reaches hP hi ⟨n, hp⟩
    simp [transient, hj]
  · have hz : (P ^ n) i j = 0 := le_antisymm (not_lt.mp hp) ((hP.pow n).1 i j)
    simp [hz]

theorem Stochastic.mulVec_mono {P : Matrix σ σ ℝ} (hP : Stochastic P)
    {v w : σ → ℝ} (h : ∀ j, v j ≤ w j) (i : σ) : (P *ᵥ v) i ≤ (P *ᵥ w) i :=
  sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hP.1 i j)

theorem pow_mulVec_le_of_superharmonic {P : Matrix σ σ ℝ} (hP : Stochastic P)
    {v : σ → ℝ} (hv : ∀ i, (P *ᵥ v) i ≤ v i) (n : ℕ) :
    ∀ i, (P ^ n *ᵥ v) i ≤ v i := by
  induction n with
  | zero => intro i; simp
  | succ n ih =>
    intro i
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    exact (hP.mulVec_mono ih i).trans (hv i)

theorem transient_superharmonic {P : Matrix σ σ ℝ} (hP : Stochastic P) :
    ∀ i, (P *ᵥ transient P) i ≤ transient P i := by
  intro i
  by_cases hi : Recurrent P i
  · have h := recurrent_pow_mulVec_transient hP hi 1
    simpa [transient, hi] using h.le
  · simpa [transient, hi] using hP.mulVec_upper (transient_le_one P) i

theorem pow_mulVec_antitone_of_superharmonic {P : Matrix σ σ ℝ} (hP : Stochastic P)
    {v : σ → ℝ} (hv : ∀ i, (P *ᵥ v) i ≤ v i) (i : σ) :
    Antitone (fun n => (P ^ n *ᵥ v) i) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [pow_succ, ← Matrix.mulVec_mulVec]
  exact (hP.pow n).mulVec_mono hv i

theorem pow_mulVec_transient_lt_one_of_reaches {P : Matrix σ σ ℝ}
    (hP : Stochastic P) {i j : σ} {n : ℕ}
    (hj : Recurrent P j) (hij : 0 < (P ^ n) i j) :
    (P ^ n *ᵥ transient P) i < 1 := by
  have hstrict : (P ^ n) i j * transient P j < (P ^ n) i j * 1 := by
    simpa [transient, hj] using hij
  calc
    (P ^ n *ᵥ transient P) i < ∑ k, (P ^ n) i k * 1 := by
      exact sum_lt_sum
        (fun k _ => mul_le_mul_of_nonneg_left (transient_le_one P k) ((hP.pow n).1 i k))
        ⟨j, mem_univ j, hstrict⟩
    _ = 1 := by simpa using (hP.pow n).2 i

/-- All rows lose a positive amount of transient mass after one common
positive number of steps. The bound is constructed from reachability. -/
theorem exists_transient_contraction {P : Matrix σ σ ℝ} (hP : Stochastic P) :
    ∃ N : ℕ, 0 < N ∧ ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧
      ∀ i, (P ^ N *ᵥ transient P) i ≤ r * transient P i := by
  have hex (i : σ) : ∃ n : ℕ, (P ^ n *ᵥ transient P) i < 1 := by
    obtain ⟨j, ⟨n, hn⟩, hj⟩ := exists_recurrent_reachable hP i
    exact ⟨n, pow_mulVec_transient_lt_one_of_reaches hP hj hn⟩
  choose n hn using hex
  let N := (univ.sup n) + 1
  have hN : ∀ i, n i ≤ N := fun i => (le_sup (mem_univ i)).trans (Nat.le_succ _)
  have hlt (i : σ) : (P ^ N *ᵥ transient P) i < 1 :=
    (pow_mulVec_antitone_of_superharmonic hP (transient_superharmonic hP) i (hN i)).trans_lt (hn i)
  by_cases hs : Nonempty σ
  · letI := hs
    obtain ⟨i₀, _, hmax⟩ := univ.exists_max_image
      (fun i => (P ^ N *ᵥ transient P) i) univ_nonempty
    refine ⟨N, Nat.succ_pos _, (P ^ N *ᵥ transient P) i₀,
      (hP.pow N).mulVec_nonneg (transient_nonneg P) i₀, hlt i₀, ?_⟩
    intro i
    by_cases hi : Recurrent P i
    · simp [recurrent_pow_mulVec_transient hP hi N, transient, hi]
    · simpa [transient, hi] using hmax i (mem_univ i)
  · letI : IsEmpty σ := not_nonempty_iff.mp hs
    exact ⟨N, Nat.succ_pos _, 0, le_rfl, zero_lt_one, fun i => isEmptyElim i⟩

end TaylorGalois.Automatic
