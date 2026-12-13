import TaylorGalois.FactorialNewtonDegree

/-! # Divisor degrees along a finite Newton chain -/

noncomputable section
namespace TaylorGalois.Factorial
open Polynomial Finset Reciprocal Tail
open scoped Classical

variable {K : Type*} [Field K] {v : DiscreteOrder K}

/-- Weighted minima move to the left when the slope parameter increases. -/
theorem weightInterval_ordered {f : K[X]} {a b c d : ℤ}
    (ha : 0 < a) (hc : 0 < c) (hs : b*c < d*a)
    {l r l' r' : ℕ} {w w' : ℤ}
    (H : WeightInterval v (a := a) (b := b) f l r w)
    (H' : WeightInterval v (a := c) (b := d) f l' r' w') :
    r' ≤ l := by
  have h1 := H.lower r' H'.right_ne
  have h2 := H'.lower l H.left_ne
  rw [← H.left_eq] at h1
  rw [← H'.right_eq] at h2
  simp only [coefficientWeight] at h1 h2
  have h1' := mul_le_mul_of_nonneg_left h1 hc.le
  have h2' := mul_le_mul_of_nonneg_left h2 ha.le
  by_contra! h
  have hcast : (l : ℤ) < r' := by exact_mod_cast h
  nlinarith [mul_pos (sub_pos.mpr hs) (sub_pos.mpr hcast)]

/-- The horizontal length of any Newton edge is divisible by its reduced
slope denominator. -/
theorem weightInterval_length_dvd {f : K[X]} {A B : ℕ} (hA : 0 < A)
    {l r : ℕ} {w : ℤ}
    (h : WeightInterval v (a := A) (b := B) f l r w) :
    A / A.gcd B ∣ r - l := by
  have he := h.left_eq.trans h.right_eq.symm
  simp only [coefficientWeight] at he
  have hd : A ∣ B * (r-l) := by
    apply Int.natCast_dvd_natCast.mp
    refine ⟨v.val (f.coeff l) - v.val (f.coeff r), ?_⟩
    rw [Nat.cast_mul, Nat.cast_sub h.le]
    linarith
  have hG : 0 < A.gcd B := Nat.gcd_pos_of_pos_left B hA
  have hc := Nat.coprime_div_gcd_div_gcd hG
  apply hc.dvd_of_dvd_mul_right
  have hd' : A / A.gcd B ∣ B * (r-l) / A.gcd B :=
    Nat.div_dvd_div (Nat.gcd_dvd_left A B) hd
  rwa [Nat.mul_comm B (r-l), Nat.mul_div_assoc _ (Nat.gcd_dvd_right A B)] at hd'

/-- A common divisor of all reduced edge denominators divides the degree
of every polynomial factor. Vertices are listed from right to left. -/
theorem factor_degree_dvd_of_chain {f : K[X]} {m D : ℕ}
    (A B : ℕ → ℕ) (V : ℕ → ℕ) (W : ℕ → ℤ)
    (hA : ∀ i ≤ m, 0 < A i)
    (hslope : ∀ i < m, B i * A (i+1) < B (i+1) * A i)
    (hedge : ∀ i ≤ m, WeightInterval v (a := A i) (b := B i)
      f (V (i+1)) (V i) (W i))
    (hstart : V 0 = f.natDegree) (hend : V (m+1) = 0)
    (hD : ∀ i ≤ m, D ∣ A i / (A i).gcd (B i))
    {g : K[X]} (hg : g ∣ f) : D ∣ g.natDegree := by
  obtain ⟨q, rfl⟩ := hg
  have hprod : g*q ≠ 0 := fun hz => (hedge 0 (Nat.zero_le _)).right_ne (by simp [hz])
  obtain ⟨hg0, hq0⟩ := mul_ne_zero_iff.mp hprod
  have hgI (i : ℕ) := exists_weightInterval (v := v) (a := A i) (b := B i) g hg0
  have hqI (i : ℕ) := exists_weightInterval (v := v) (a := A i) (b := B i) q hq0
  choose L R T H using hgI
  choose L' R' T' H' using hqI
  have hLR (i : ℕ) (hi : i ≤ m) :
      V (i+1) = L i+L' i ∧ V i = R i+R' i := by
    have hz := (hedge i hi).unique ((H i).mul (by exact_mod_cast hA i hi) (H' i))
    exact ⟨hz.1, hz.2.1⟩
  have hnext (i : ℕ) (hi : i < m) : L i = R (i+1) := by
    have hab : (B i : ℤ) * A (i+1) < B (i+1) * A i := by exact_mod_cast hslope i hi
    have h1 := weightInterval_ordered (v := v) (by exact_mod_cast hA i hi.le)
      (by exact_mod_cast hA (i+1) hi) hab (H i) (H (i+1))
    have h2 := weightInterval_ordered (v := v) (by exact_mod_cast hA i hi.le)
      (by exact_mod_cast hA (i+1) hi) hab (H' i) (H' (i+1))
    have h3 := (hLR i hi.le).1
    have h4 := (hLR (i+1) hi).2
    omega
  have hlast : L m = 0 := by
    have h := (hLR m le_rfl).1
    rw [hend] at h
    omega
  have hlen (i : ℕ) (hi : i ≤ m) : D ∣ R i - L i :=
    (hD i hi).trans (weightInterval_length_dvd (hA i hi) (H i))
  have hdiv (j : ℕ) (hj : j ≤ m) : D ∣ R (m-j) := by
    induction j with
    | zero => simpa [hlast] using hlen m le_rfl
    | succ j ih =>
      have hjm : j ≤ m := by omega
      have hidx : m-(j+1) < m := by omega
      have he : m-(j+1)+1 = m-j := by omega
      have hn := hnext (m-(j+1)) hidx
      rw [he] at hn
      have hd := dvd_add (hlen (m-(j+1)) (by omega)) (hn ▸ ih hjm)
      rwa [Nat.sub_add_cancel (H (m-(j+1))).le] at hd
  have hzero : R 0 = g.natDegree := by
    have h := (hLR 0 (Nat.zero_le _)).2
    rw [hstart, natDegree_mul hg0 hq0] at h
    have h1 := le_natDegree_of_ne_zero (H 0).right_ne
    have h2 := le_natDegree_of_ne_zero (H' 0).right_ne
    omega
  simpa [hzero] using hdiv m le_rfl

end TaylorGalois.Factorial
