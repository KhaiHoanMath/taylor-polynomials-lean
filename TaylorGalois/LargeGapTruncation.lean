import TaylorGalois.LargeGapTails

/-!
# Exactness of the truncated product

The two-unit budget permits at most two nonzero coefficients beyond index
`k`. If the other factor has degree at most `k`, cancellation in a product
with a long zero interval forces these indices to be at most `3*k`.
Consequently a truncation length greater than `4*k` determines the product.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.LargeGap
open Polynomial Finset

theorem three_tail_squares_le {a : ℤ[X]} {k i j l : ℕ}
    (hi : k < i) (hj : k < j) (hl : k < l)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    weight (low a k) + a.coeff i^2 + a.coeff j^2 + a.coeff l^2 ≤ weight a := by
  have h := sum_sq_le_weight a (insert i (insert j (insert l (range (k+1)))))
  rw [sum_insert (by simp [hij, hil]; omega),
    sum_insert (by simp [hjl]; omega), sum_insert (by simp; omega),
    ← weight_low] at h
  linarith

theorem no_three_tails {a b : ℤ[X]} {N : ℤ} {k i j l : ℕ}
    (hc : (a*b).coeff k = -(N*(N+1)))
    (hw : weight a + weight b ≤ budget N)
    (hi : k < i) (hj : k < j) (hl : k < l)
    (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (hai : a.coeff i ≠ 0) (haj : a.coeff j ≠ 0) (hal : a.coeff l ≠ 0) : False := by
  have ht := three_tail_squares_le hi hj hl hij hil hjl (a := a)
  have hb := weight_low_le b k
  have hai' := one_le_sq_of_ne_zero hai
  have haj' := one_le_sq_of_ne_zero haj
  have hal' := one_le_sq_of_ne_zero hal
  have hs := completion_of_squares a b k
  rw [hc] at hs
  have hsn : 0 ≤ ∑ u ∈ range (k+1), (a.coeff u + b.coeff (k-u))^2 :=
    sum_nonneg (fun _ _ => sq_nonneg _)
  dsimp [budget] at hw
  nlinarith

/-- A vanishing product coefficient forces another coefficient within `k`
positions below any nonzero coefficient of the first factor. -/
theorem lower_nonzero_of_product_zero {a b : ℤ[X]} {k i : ℕ}
    (hb : b.natDegree ≤ k) (hb0 : b.coeff 0 ≠ 0)
    (hai : a.coeff i ≠ 0) (hzero : (a*b).coeff i = 0) :
    ∃ j : ℕ, i-k ≤ j ∧ j < i ∧ a.coeff j ≠ 0 := by
  have hz : (∑ s ∈ range (i+1), b.coeff s * a.coeff (i-s)) = 0 := by
    have hz' : (b*a).coeff i = 0 := by simpa only [mul_comm] using hzero
    simpa only [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] using hz'
  have he := sum_erase_add (range (i+1))
    (fun s => b.coeff s*a.coeff (i-s)) (show 0 ∈ range (i+1) by simp)
  rw [hz, Nat.sub_zero] at he
  have hne : (∑ s ∈ (range (i+1)).erase 0, b.coeff s*a.coeff (i-s)) ≠ 0 := by
    intro h
    rw [h, zero_add] at he
    exact (mul_ne_zero hb0 hai) he
  obtain ⟨s, hs, hval⟩ := exists_ne_zero_of_sum_ne_zero hne
  have hs0 := (mem_erase.mp hs).1
  have hsi : s ≤ i := Nat.le_of_lt_succ (mem_range.mp (mem_erase.mp hs).2)
  have hsk : s ≤ k := by
    by_contra h
    have hbs := coeff_eq_zero_of_natDegree_lt (p := b) (by omega : b.natDegree < s)
    exact hval (by rw [hbs, zero_mul])
  refine ⟨i-s, by omega, by omega, ?_⟩
  exact right_ne_zero_of_mul hval

theorem degree_le_three_mul_of_other_low {a b : ℤ[X]} {N : ℤ} {k m : ℕ}
    (hN : 0 < N) (hk : 0 < k) (ha : a.natDegree < m) (hb : b.natDegree ≤ k)
    (hc : ∀ i < m, (a*b).coeff i = (front N k * back N).coeff i)
    (hkm : k < m) (hw : weight a + weight b ≤ budget N) : a.natDegree ≤ 3*k := by
  have h0 := hc 0 (by omega)
  rw [mul_coeff_zero, front_back_zero N hk] at h0
  have hb0 : b.coeff 0 ≠ 0 := by intro h; rw [h, mul_zero] at h0; omega
  have hcross : (a*b).coeff k = -(N*(N+1)) :=
    (hc k hkm).trans (front_back_middle N hk)
  have hzero (i : ℕ) (hki : k < i) (him : i < m) : (a*b).coeff i = 0 := by
    rw [hc i him]
    exact coeff_eq_zero_of_natDegree_lt ((front_back_degree N k).trans_lt hki)
  by_contra hdeg
  have hdeg' : 3*k < a.natDegree := by omega
  have hai : a.coeff a.natDegree ≠ 0 := by
    rw [coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hdeg')
  obtain ⟨j, hjlo, hjhi, haj⟩ := lower_nonzero_of_product_zero hb hb0 hai
    (hzero _ (by omega) ha)
  obtain ⟨l, hllo, hlhi, hal⟩ := lower_nonzero_of_product_zero hb hb0 haj
    (hzero _ (by omega) (by omega))
  exact no_three_tails hcross hw (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) hai haj hal

/-- For this family the product-stability threshold is independent of `N`. -/
theorem truncation_exact {a b : ℤ[X]} {N : ℤ} {k m : ℕ}
    (hN : 0 < N) (hk : 0 < k) (hm : 4*k < m)
    (ha : a.natDegree < m) (hb : b.natDegree < m)
    (hc : ∀ i < m, (a*b).coeff i = (front N k * back N).coeff i)
    (hw : weight a + weight b ≤ budget N) : a*b = front N k * back N := by
  have hlow : ∀ i ≤ k, (a*b).coeff i = (front N k * back N).coeff i :=
    fun i hi => hc i (by omega)
  have hd : (a*b).natDegree < m := by
    rcases one_factor_low hN hk hlow hw with hal | hbl
    · have hbl' := degree_le_three_mul_of_other_low hN hk hb hal
        (by simpa only [mul_comm b a] using hc) (by omega)
        (by simpa only [add_comm] using hw)
      exact natDegree_mul_le.trans_lt (by omega)
    · have hal' := degree_le_three_mul_of_other_low hN hk ha hbl hc (by omega) hw
      exact natDegree_mul_le.trans_lt (by omega)
  ext i
  by_cases hi : i < m
  · exact hc i hi
  · rw [coeff_eq_zero_of_natDegree_lt (by omega),
      coeff_eq_zero_of_natDegree_lt ((front_back_degree N k).trans_lt (by omega))]

end TaylorGalois.LargeGap
