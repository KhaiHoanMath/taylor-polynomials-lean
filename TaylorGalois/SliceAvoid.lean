import TaylorGalois.Slice

/-!
# Loss from divisibility by a bounded integer

For fixed m dividing an index, the corresponding prime is determined
modulo m. Coprimality of the index with q forces m to be odd. Thus a
nonempty set of discarded primes lies in one class modulo qm, whose
limiting logarithmic mass is at most half that of the original packet.
-/

namespace TaylorGalois.Slice
open Filter Finset PrimeSupply
open scoped Topology

variable {a : ℤ} {b c q r m : ℕ} (h : Profile a b c q r)
include h

private theorem Profile.lifted_upper (hm : 2 ≤ m) :
    ∀ᶠ n : ℕ in atTop, m.Coprime q → ∀ y : ZMod (q*m), IsUnit y →
      (∑ p ∈ band y (start b c) (stop b c) n, Real.log p) ≤ 3/5 * width b c q * n := by
  by_cases hmq : m.Coprime q
  · have hφ : 2 ≤ m.totient := by
      by_contra! ht
      have hd := (Nat.dvd_two_of_totient_le_one (by omega : 0 < m) (by omega)).trans h.even
      have hg := hmq.gcd_eq_one
      rw [Nat.gcd_eq_left hd] at hg
      omega
    have hφ' : (2:ℝ) ≤ m.totient := by exact_mod_cast hφ
    have hlt : (stop b c - start b c) / ((q*m).totient:ℝ) < 3/5 * width b c q := by
      have he : (stop b c - start b c) / ((q*m).totient:ℝ) = width b c q / m.totient := by
        rw [Nat.totient_mul hmq.symm, Nat.cast_mul]
        unfold width stop start
        ring
      rw [he, div_lt_iff₀ (by linarith : 0 < (m.totient:ℝ))]
      nlinarith only [h.positive, mul_le_mul_of_nonneg_left hφ' h.positive.le]
    have : NeZero (q*m) := ⟨(Nat.mul_pos h.pos (by omega : 0 < m)).ne'⟩
    have hw : ∀ᶠ n : ℕ in atTop, ∀ y : ZMod (q*m), IsUnit y →
        (∑ p ∈ band y (start b c) (stop b c) n, Real.log p) ≤ 3/5 * width b c q * n := by
      refine eventually_all.mpr fun y => ?_
      by_cases hy : IsUnit y
      · filter_upwards [(band_limit y hy h.endpoints.1 h.endpoints.2).eventually
          (gt_mem_nhds hlt), eventually_gt_atTop 0] with n hn hn'
        intro _
        exact ((div_lt_iff₀ (by positivity : 0 < (n:ℝ))).mp hn).le
      · exact Eventually.of_forall fun _ hy' => (hy hy').elim
    exact hw.mono fun _ hw' _ => hw'
  · exact Eventually.of_forall fun _ hc => (hmq hc).elim

private theorem Profile.same_residue {p p' j j' : ℕ}
    (hp : a+b*(j:ℤ) = (c:ℤ)*p) (hj : m ∣ j)
    (hp' : a+b*(j':ℤ) = (c:ℤ)*p') (hj' : m ∣ j')
    (hcop : m.Coprime q) : p ≡ p' [MOD m] := by
  apply Nat.ModEq.cancel_left_of_coprime (hcop.of_dvd_right h.div).gcd_eq_one
  rw [Nat.modEq_iff_dvd, Nat.cast_mul, Nat.cast_mul, ← hp, ← hp',
    add_sub_add_left_eq_sub, ← mul_sub]
  exact dvd_mul_of_dvd_right (dvd_sub (by exact_mod_cast hj') (by exact_mod_cast hj)) _

/-- Discarding indices divisible by one m costs at most three fifths
of the asymptotic mass, uniformly over a fixed finite range of m. -/
theorem Profile.fixed_loss (M : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 2 ≤ m → m < M →
      ∀ S : Finset ℕ, S ⊆ packet b c q r n →
      (∀ p ∈ S, ∃ j : ℕ, a+b*(j:ℤ) = (c:ℤ)*p ∧ j.Coprime q ∧ m ∣ j) →
      (∑ p ∈ S, Real.log p) ≤ 3/5 * width b c q * n := by
  have hw : ∀ᶠ n : ℕ in atTop, ∀ m ∈ Ico 2 M, m.Coprime q →
      ∀ y : ZMod (q*m), IsUnit y →
      (∑ p ∈ band y (start b c) (stop b c) n, Real.log p) ≤ 3/5 * width b c q * n :=
    (eventually_all_finset _).mpr fun _ hm => h.lifted_upper (mem_Ico.mp hm).1
  filter_upwards [hw, (tendsto_natCast_atTop_atTop.const_mul_atTop h.endpoints.1).eventually
    (eventually_ge_atTop ((q*M:ℕ):ℝ))] with n hn hl
  intro m hm hm' S hS hd
  rcases S.eq_empty_or_nonempty with hempty|⟨p,hp⟩
  · rw [hempty,sum_empty]
    have := h.positive
    positivity
  obtain ⟨j,hj,hcop,hdiv⟩ := hd p hp
  have hc := Nat.Coprime.of_dvd_left hdiv hcop
  obtain ⟨hpr,hlo,-,hres⟩ := (mem_band _ h.endpoints.1 h.endpoints.2).mp (hS hp)
  have hpp : q*m < p :=
    (Nat.mul_le_mul_left q hm'.le).trans_lt (by exact_mod_cast hl.trans_lt hlo)
  have hu : IsUnit (p : ZMod (q*m)) := (ZMod.isUnit_iff_coprime _ _).mpr
    (hpr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt
      (Nat.mul_pos h.pos (by omega)) hpp))
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ ?_)
    (hn m (mem_Ico.mpr ⟨hm,hm'⟩) hc p hu)
  · intro x hx
    obtain ⟨i,hi,-,hdiv'⟩ := hd x hx
    obtain ⟨hx',hlo',hhi',hres'⟩ := (mem_band _ h.endpoints.1 h.endpoints.2).mp (hS hx)
    refine (mem_band _ h.endpoints.1 h.endpoints.2).mpr ⟨hx',hlo',hhi',?_⟩
    rw [ZMod.natCast_eq_natCast_iff, ← Nat.modEq_and_modEq_iff_modEq_mul hc.symm]
    exact ⟨(ZMod.natCast_eq_natCast_iff _ _ _).mp (hres'.trans hres.symm),
      h.same_residue hi hdiv' hj hdiv hc⟩
  · intro x hx _
    have hx' := ((mem_band _ h.endpoints.1 h.endpoints.2).mp hx).1.pos
    exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ x from hx'))

end TaylorGalois.Slice
