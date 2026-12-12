import TaylorGalois.PrescribeCodes

/-!
# Executable positive bounds from rational approximations

Search for an approximation greater than twice its error radius.
That radius is a positive rational strictly below the prescribed real
bound. The next coefficient is also restricted by two explicit
rational inequalities to enforce the decay and separation conditions.
-/

namespace TaylorGalois.Prescription.Effective

private theorem precision_exists {ε : ℕ → ℝ} (q : ℕ → ℕ → ℚ)
    (hq : ∀ n, 2 ≤ n → ∀ k, |(q n k : ℝ) - ε n| ≤ ((2 : ℝ) ^ k)⁻¹)
    (he : ∀ n, 2 ≤ n → 0 < ε n) (n : ℕ) (hn : 2 ≤ n) :
    ∃ k : ℕ, 2 * ((2 : ℚ) ^ k)⁻¹ < q n k := by
  have hpos := he n hn
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < ε n / 3 by positivity)
    (show (2 : ℝ)⁻¹ < 1 by norm_num)
  rw [inv_pow] at hk
  have hl := (abs_le.mp (hq n hn k)).1
  refine ⟨k, ?_⟩
  apply (Rat.cast_lt (K := ℝ)).mp
  push_cast
  linarith

/-- A total computation of a positive rational below a positive real
specified by rational approximations with error at most `2^(-k)`. -/
def upper {ε : ℕ → ℝ} (q : ℕ → ℕ → ℚ)
    (hq : ∀ n, 2 ≤ n → ∀ k, |(q n k : ℝ) - ε n| ≤ ((2 : ℝ) ^ k)⁻¹)
    (he : ∀ n, 2 ≤ n → 0 < ε n) (n : ℕ) (hn : 2 ≤ n) :
    {u : ℚ // 0 < u ∧ (u : ℝ) < ε n} := by
  let k := search (fun i : ℕ => 2 * ((2 : ℚ) ^ i)⁻¹ < q n i)
    (precision_exists q hq he n hn)
  refine ⟨((2 : ℚ) ^ k.val)⁻¹, by positivity, ?_⟩
  have hh : 2 * ((2 : ℝ) ^ k.val)⁻¹ < (q n k.val : ℝ) := by
    have ht := (Rat.cast_lt (K := ℝ)).mpr k.property
    push_cast at ht
    exact ht
  have h := (abs_le.mp (hq n hn k.val)).2
  push_cast
  linarith

/-- The real sequence appears only in a proposition, so evaluation of
`upperQ` uses rational arithmetic even for a noncomputable real sequence. -/
def ValidApprox (q : ℕ → ℕ → ℚ) : Prop :=
  ∃ ε : ℕ → ℝ, (∀ n, 2 ≤ n → ∀ k, |(q n k : ℝ) - ε n| ≤ ((2 : ℝ) ^ k)⁻¹) ∧
    (∀ n, 2 ≤ n → 0 < ε n)

def upperQ (q : ℕ → ℕ → ℚ) (h : ValidApprox q) (n : ℕ) (hn : 2 ≤ n) : ℚ :=
  let k := search (fun i : ℕ => 2 * ((2 : ℚ) ^ i)⁻¹ < q n i)
    (by obtain ⟨_, hq, he⟩ := h; exact precision_exists q hq he n hn)
  ((2 : ℚ) ^ k.val)⁻¹

theorem upperQ_spec {ε : ℕ → ℝ} (q : ℕ → ℕ → ℚ)
    (hq : ∀ n, 2 ≤ n → ∀ k, |(q n k : ℝ) - ε n| ≤ ((2 : ℝ) ^ k)⁻¹)
    (he : ∀ n, 2 ≤ n → 0 < ε n) (n : ℕ) (hn : 2 ≤ n) :
    0 < upperQ q ⟨ε, hq, he⟩ n hn ∧ (upperQ q ⟨ε, hq, he⟩ n hn : ℝ) < ε n :=
  (upper q hq he n hn).property

/-- A single rational bound enforcing all three prefix inequalities. -/
def stepBound (a : ℕ → ℚ) (n : ℕ) (u : ℚ) : ℚ :=
  min u (min ((2 : ℚ) ^ (n ^ 2))⁻¹ (a (n - 1) ^ 2 / (4 * a (n - 2))))

theorem stepBound_pos {a : ℕ → ℚ} {n : ℕ} {u : ℚ}
    (ha : ∀ i < n, 0 < a i) (hn : 2 ≤ n) (hu : 0 < u) : 0 < stepBound a n u := by
  have h₁ := ha (n - 1) (by omega)
  have h₂ := ha (n - 2) (by omega)
  unfold stepBound
  exact lt_min hu (lt_min (by positivity) (by positivity))

theorem stepBound_spec {a b : ℕ → ℚ} {n : ℕ} {u : ℚ} {ε : ℕ → ℝ}
    (ha : ∀ i < n, 0 < a i) (hn : 2 ≤ n) (hu : (u : ℝ) < ε n)
    (hb : ∀ i < n, b i = a i) (ht : b n < stepBound a n u) : Bounds ε n b := by
  unfold stepBound at ht
  simp only [lt_min_iff] at ht
  obtain ⟨ht₁, ht₂, ht₃⟩ := ht
  have h₂r := (Rat.cast_lt (K := ℝ)).mpr ht₂
  push_cast at h₂r
  refine ⟨lt_trans (by exact_mod_cast ht₁) hu, h₂r, ?_⟩
  have h₂ := ha (n - 2) (by omega)
  rw [hb _ (by omega : n - 2 < n), hb _ (by omega : n - 1 < n), mul_comm]
  exact (lt_div_iff₀ (by positivity)).mp ht₃

end TaylorGalois.Prescription.Effective
