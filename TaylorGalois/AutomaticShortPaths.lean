import TaylorGalois.AutomaticRecurrent
import Mathlib.Algebra.GCDMonoid.Finset

/-!
# Short return paths and the canonical stochastic period

Reachability in a finite positive-entry graph has a witness of length
strictly below the number of states. Consequently every state on a
positive cycle has a return time between one and that number. The least
common multiple of these integers therefore gives a positive diagonal
entry at every recurrent state of that power.
-/

open Finset Matrix
open scoped Classical

noncomputable section
namespace TaylorGalois.Automatic

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

def reachableWithin (P : Matrix σ σ ℝ) (i : σ) (n : ℕ) : Finset σ :=
  univ.filter (fun j => ∃ k ≤ n, 0 < (P ^ k) i j)

@[simp] theorem mem_reachableWithin (P : Matrix σ σ ℝ) (i j : σ) (n : ℕ) :
    j ∈ reachableWithin P i n ↔ ∃ k ≤ n, 0 < (P ^ k) i j := by
  simp [reachableWithin]

theorem reachableWithin_mono (P : Matrix σ σ ℝ) (i : σ) :
    Monotone (reachableWithin P i) := by
  intro m n hmn j hj
  obtain ⟨k, hk, hpos⟩ := (mem_reachableWithin P i j m).mp hj
  exact (mem_reachableWithin P i j n).mpr ⟨k, hk.trans hmn, hpos⟩

theorem reachableWithin_step {P : Matrix σ σ ℝ} (hP : Stochastic P)
    {i j k : σ} {n : ℕ} (hj : j ∈ reachableWithin P i n) (hjk : 0 < P j k) :
    k ∈ reachableWithin P i (n+1) := by
  obtain ⟨m, hm, hp⟩ := (mem_reachableWithin P i j n).mp hj
  refine (mem_reachableWithin P i k (n+1)).mpr ⟨m+1, by omega, ?_⟩
  rw [pow_succ]
  exact (mul_pos_iff (hP.pow m).1 hP.1 i k).mpr ⟨j, hp, hjk⟩

theorem reachableWithin_complete_of_stable {P : Matrix σ σ ℝ} (hP : Stochastic P)
    {i : σ} {n : ℕ} (he : reachableWithin P i n = reachableWithin P i (n+1)) :
    ∀ j, Reaches P i j → j ∈ reachableWithin P i n := by
  intro j hj
  have hpath := (reaches_iff_reflTransGen hP i j).mp hj
  clear hj
  induction hpath with
  | refl => exact (mem_reachableWithin P i i n).mpr ⟨0, Nat.zero_le _, by simp⟩
  | tail _ hstep ih =>
    rw [he]
    exact reachableWithin_step hP ih hstep

theorem reachableWithin_complete_or_card {P : Matrix σ σ ℝ} (hP : Stochastic P)
    (i : σ) (n : ℕ) :
    (∀ j, Reaches P i j → j ∈ reachableWithin P i n) ∨
      n+1 ≤ (reachableWithin P i n).card := by
  induction n with
  | zero =>
    right
    exact card_pos.mpr ⟨i, (mem_reachableWithin P i i 0).mpr ⟨0, le_rfl, by simp⟩⟩
  | succ n ih =>
    by_cases hall : ∀ j, Reaches P i j → j ∈ reachableWithin P i n
    · left
      intro j hj
      exact reachableWithin_mono P i (Nat.le_succ n) (hall j hj)
    · have hcard := ih.resolve_left hall
      have hne : reachableWithin P i n ≠ reachableWithin P i (n+1) := by
        intro he
        exact hall (reachableWithin_complete_of_stable hP he)
      have hstrict := card_lt_card ((ssubset_iff_subset_ne).mpr
        ⟨reachableWithin_mono P i (Nat.le_succ n), hne⟩)
      simp only [Nat.succ_eq_add_one] at hstrict
      right
      change n+1+1 ≤ (reachableWithin P i (n+1)).card
      omega

/-- Every reachable pair has a path of length at most `card σ - 1`. -/
theorem exists_short_reach {P : Matrix σ σ ℝ} (hP : Stochastic P)
    {i j : σ} (hij : Reaches P i j) :
    ∃ n < Fintype.card σ, 0 < (P ^ n) i j := by
  have hs : 0 < Fintype.card σ := Fintype.card_pos_iff.mpr ⟨i⟩
  have hall : j ∈ reachableWithin P i (Fintype.card σ - 1) := by
    rcases reachableWithin_complete_or_card hP i (Fintype.card σ - 1) with h | h
    · exact h j hij
    · have hc : (reachableWithin P i (Fintype.card σ - 1)).card = Fintype.card σ := by
        have hu := (reachableWithin P i (Fintype.card σ - 1)).card_le_univ
        omega
      rw [(reachableWithin P i (Fintype.card σ - 1)).eq_univ_of_card hc]
      exact mem_univ _
  obtain ⟨n, hn, hp⟩ := (mem_reachableWithin P i j _).mp hall
  exact ⟨n, by omega, hp⟩

/-- Every positive return has a positive return of length at most the
number of states. No irreducibility assumption is used. -/
theorem exists_short_return {P : Matrix σ σ ℝ} (hP : Stochastic P)
    {i : σ} {n : ℕ} (hn : 0 < n) (hp : 0 < (P ^ n) i i) :
    ∃ t : ℕ, 0 < t ∧ t ≤ Fintype.card σ ∧ 0 < (P ^ t) i i := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [pow_succ', mul_pos_iff hP.1 (hP.pow m).1] at hp
  obtain ⟨j, hij, hji⟩ := hp
  obtain ⟨k, hk, hki⟩ := exists_short_reach hP (show Reaches P j i from ⟨m, hji⟩)
  refine ⟨k+1, by omega, by omega, ?_⟩
  rw [pow_succ']
  exact (mul_pos_iff hP.1 (hP.pow k).1 i i).mpr ⟨j, hij, hki⟩

/-- The manuscript's least-common-multiple period, including the empty
state-space convention `lcm ∅ = 1`. -/
def canonicalPeriod (σ : Type*) [Fintype σ] : ℕ :=
  (Icc 1 (Fintype.card σ)).lcm id

theorem canonicalPeriod_pos : 0 < canonicalPeriod σ := by
  apply Nat.pos_of_ne_zero
  rw [canonicalPeriod, Finset.lcm_ne_zero_iff]
  intro k hk
  have hk1 := (mem_Icc.mp hk).1
  change k ≠ 0
  omega

theorem dvd_canonicalPeriod {t : ℕ} (ht : 0 < t) (hts : t ≤ Fintype.card σ) :
    t ∣ canonicalPeriod σ :=
  dvd_lcm (f := id) (mem_Icc.mpr ⟨ht, hts⟩)

theorem diagonal_pow_pos {P : Matrix σ σ ℝ} (hP : Stochastic P)
    {i : σ} (hi : 0 < P i i) (n : ℕ) : 0 < (P ^ n) i i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    exact (mul_pos_iff (hP.pow n).1 hP.1 i i).mpr ⟨i, ih, hi⟩

theorem canonicalPeriod_diagonal_pos_of_return {P : Matrix σ σ ℝ}
    (hP : Stochastic P) {i : σ} {n : ℕ} (hn : 0 < n) (hp : 0 < (P ^ n) i i) :
    0 < (P ^ canonicalPeriod σ) i i := by
  obtain ⟨t, ht, hts, hti⟩ := exists_short_return hP hn hp
  obtain ⟨k, hk⟩ := dvd_canonicalPeriod ht hts
  rw [hk, pow_mul]
  exact diagonal_pow_pos (hP.pow t) hti k

/-- Each recurrent state of the canonical power has a positive self-loop. -/
theorem canonicalPeriod_recurrent_diagonal {P : Matrix σ σ ℝ}
    (hP : Stochastic P) {i : σ} (hi : Recurrent (P ^ canonicalPeriod σ) i) :
    0 < (P ^ canonicalPeriod σ) i i := by
  let Q := P ^ canonicalPeriod σ
  have hQ : Stochastic Q := hP.pow _
  have hmass : 0 < ∑ j, Q i j := by rw [hQ.2]; norm_num
  obtain ⟨j, _, hij⟩ := (sum_pos_iff_of_nonneg (fun j _ => hQ.1 i j)).mp hmass
  obtain ⟨n, hji⟩ := hi j ⟨1, by simpa using hij⟩
  have hp : 0 < (Q ^ (n+1)) i i := by
    rw [pow_succ']
    exact (mul_pos_iff hQ.1 (hQ.pow n).1 i i).mpr ⟨j, hij, hji⟩
  have he : Q ^ (n+1) = P ^ (canonicalPeriod σ * (n+1)) := by rw [pow_mul]
  rw [he] at hp
  exact canonicalPeriod_diagonal_pos_of_return hP
    (Nat.mul_pos canonicalPeriod_pos (Nat.succ_pos _)) hp

end TaylorGalois.Automatic
