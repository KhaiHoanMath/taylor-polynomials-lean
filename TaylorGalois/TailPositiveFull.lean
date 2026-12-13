import TaylorGalois.TailFirstIndex

/-!
# The complete positive rational-family classification

For every k at least one and n at least k, the Taylor section of
(1+X^k)/(1-X) has the full symmetric root action exactly when
k and n+1 are coprime. The frequency formula has no remaining
Galois-group or local-field hypothesis.
-/

noncomputable section
namespace TaylorGalois.Tail
open Filter Topology Frequency

/-- Every coprime section of the positive rational family has group S_n. -/
theorem positive_symmetric {k n : ℕ} (hk : 0 < k) (hn : k ≤ n)
    (hc : k.Coprime (n+1)) : Means.symmetric (positive 1 k n) := by
  by_cases h1 : k = 1
  · subst k
    exact positive_first_symmetric hn
  · exact positive_large_index_symmetric (by omega) hn hc

/-- The full exact classification, with no degree exceptions. -/
theorem positive_symmetric_iff {k n : ℕ} (hk : 0 < k) (hn : k ≤ n) :
    Means.symmetric (positive 1 k n) ↔ k.Coprime (n+1) :=
  ⟨positive_symmetric_coprime hk hn,positive_symmetric hk hn⟩

/-- The manuscript's totient frequency triple for every positive index. -/
theorem positive_frequency_unconditional {k : ℕ} (hk : 0 < k) :
    Tendsto (triple (Means.S (positive 1 k)) (Means.A (positive 1 k))
      (Means.O (positive 1 k))) atTop
      (𝓝 ((k.totient : ℝ)/k, 0, 1-(k.totient : ℝ)/k)) := by
  apply positive_frequency hk
  filter_upwards [eventually_ge_atTop k] with n hn hc
  exact positive_symmetric hk hn hc

end TaylorGalois.Tail
