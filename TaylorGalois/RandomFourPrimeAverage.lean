import TaylorGalois.RandomFourierCRT
import TaylorGalois.RandomSieveIteration

/-!
# The tested four-prime Fourier average

The Chinese-remainder identities supply all suffix marginals of the
concrete Fourier transform. Inserting those bounds into the four-field
large-sieve iteration gives a simultaneous estimate over four independent
polynomial Farey variables, with explicit constants and arbitrary ordered
coordinate cutoffs. The input is the repository's existing FourierTest.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 800000
namespace TaylorGalois.RandomPolynomial
open Finset Real Polynomial
open scoped BigOperators Classical

/-- The Fourier norm at the sum of four residue-field frequencies. -/
def fourierFourProfile {L q₁ q₂ q₃ q₄ : ℕ} (p : Fin L → ℝ)
    (a : ZMod q₁) (b : ZMod q₂) (c : ZMod q₃) (e : ZMod q₄) : ℝ :=
  ‖intervalFourier p ((a.val : ℝ)/q₁+((b.val : ℝ)/q₂+((c.val : ℝ)/q₃+(e.val : ℝ)/q₄)))‖

private theorem marginal_four {L q₁ q₂ q₃ q₄ : ℕ}
    [Fact q₁.Prime] [Fact q₂.Prime] [Fact q₃.Prime] [Fact q₄.Prime]
    {p : Fin L → ℝ} (h : Fourier26.FourierTest p)
    (hprod : q₁*(q₂*(q₃*q₄))=210)
    (a : ZMod q₁) (b : ZMod q₂) (c : ZMod q₃) :
    (∑ e : ZMod q₄, fourierFourProfile p a b c e) ≤ (199/200 : ℝ)*Real.sqrt q₄ := by
  let l : ℤ := (q₂*q₃*a.val+q₁*q₃*b.val+q₁*q₂*c.val : ℕ)
  have he (e : ZMod q₄) :
      (a.val : ℝ)/q₁+((b.val : ℝ)/q₂+((c.val : ℝ)/q₃+(e.val : ℝ)/q₄)) =
        (e.val : ℝ)/q₄+(l : ℝ)/(q₁*(q₂*q₃) : ℕ) := by
    dsimp [l]
    push_cast
    field_simp [NeZero.ne (q₁ : ℝ),NeZero.ne (q₂ : ℝ),NeZero.ne (q₃ : ℝ),NeZero.ne (q₄ : ℝ)]
    ring
  simp only [fourierFourProfile,he]
  apply fourPrime_coordinate_sum h _ (Fact.out : q₄.Prime).one_lt l
  simpa only [mul_assoc,mul_comm,mul_left_comm] using hprod

private theorem marginal_three {L q₁ q₂ q₃ q₄ : ℕ}
    [Fact q₁.Prime] [Fact q₂.Prime] [Fact q₃.Prime] [Fact q₄.Prime]
    {p : Fin L → ℝ} (h : Fourier26.FourierTest p) (hc : q₃.Coprime q₄)
    (hprod : q₁*(q₂*(q₃*q₄))=210) (a : ZMod q₁) (b : ZMod q₂) :
    (∑ c : ZMod q₃, ∑ e : ZMod q₄, fourierFourProfile p a b c e) ≤
      (199/200 : ℝ)*Real.sqrt (q₃*q₄) := by
  let l : ℤ := (q₂*a.val+q₁*b.val : ℕ)
  have he (c : ZMod q₃) (e : ZMod q₄) :
      (a.val : ℝ)/q₁+((b.val : ℝ)/q₂+((c.val : ℝ)/q₃+(e.val : ℝ)/q₄)) =
        ((c.val : ℝ)/q₃+(e.val : ℝ)/q₄)+(l : ℝ)/(q₁*q₂ : ℕ) := by
    dsimp [l]
    push_cast
    field_simp [NeZero.ne (q₁ : ℝ),NeZero.ne (q₂ : ℝ),NeZero.ne (q₃ : ℝ),NeZero.ne (q₄ : ℝ)]
    ring
  simp only [fourierFourProfile,he]
  apply fourPrime_double_coordinate_sum h hc _ _ l
  · simpa only [mul_assoc,mul_comm,mul_left_comm] using hprod
  · exact (Fact.out : q₃.Prime).one_lt.trans_le
      (Nat.le_mul_of_pos_right q₃ (Fact.out : q₄.Prime).pos)

private theorem marginal_two {L q₁ q₂ q₃ q₄ : ℕ}
    [Fact q₁.Prime] [Fact q₂.Prime] [Fact q₃.Prime] [Fact q₄.Prime]
    {p : Fin L → ℝ} (h : Fourier26.FourierTest p)
    (hc₃ : q₃.Coprime q₄) (hc₂ : q₂.Coprime (q₃*q₄))
    (hprod : q₁*(q₂*(q₃*q₄))=210) (a : ZMod q₁) :
    (∑ b : ZMod q₂, ∑ c : ZMod q₃, ∑ e : ZMod q₄, fourierFourProfile p a b c e) ≤
      (199/200 : ℝ)*Real.sqrt (q₂*(q₃*q₄)) := by
  have hq : 1 < q₂*(q₃*q₄) := (Fact.out : q₂.Prime).one_lt.trans_le
    (Nat.le_mul_of_pos_right q₂ (Nat.mul_pos (Fact.out : q₃.Prime).pos (Fact.out : q₄.Prime).pos))
  have hh := fourPrime_triple_coordinate_sum (r := q₁) h hc₃ hc₂
    (by simpa only [mul_comm] using hprod) hq (a.val : ℤ)
  simpa only [fourierFourProfile,Int.cast_natCast,add_comm] using hh

/-- Simultaneous four-prime L1 averaging from the existing concrete Fourier test. -/
theorem fourPrime_farey_average {L q₁ q₂ q₃ q₄ : ℕ}
    [Fact q₁.Prime] [Fact q₂.Prime] [Fact q₃.Prime] [Fact q₄.Prime]
    {p : Fin L → ℝ} (h : Fourier26.FourierTest p)
    (hc₃ : q₃.Coprime q₄) (hc₂ : q₂.Coprime (q₃*q₄))
    (hc₁ : q₁.Coprime (q₂*(q₃*q₄))) (hprod : q₁*(q₂*(q₃*q₄))=210)
    (d₁ d₂ d₃ d₄ t₁ t₂ t₃ t₄ : ℕ)
    (ht₁ : t₁ ≤ t₂) (ht₂ : t₂ ≤ t₃) (ht₃ : t₃ ≤ t₄)
    (h₁ : t₁ ≤ 2*d₁) (h₂ : t₂ ≤ 2*d₂) (h₃ : t₃ ≤ 2*d₃) (h₄ : t₄ ≤ 2*d₄) :
    (∑ u : FareyPair (ZMod q₁) d₁, ∑ v : FareyPair (ZMod q₂) d₂,
      ∑ z : FareyPair (ZMod q₃) d₃, ∑ e : FareyPair (ZMod q₄) d₄,
      ∏ j ∈ range t₄, fourierFourProfile p (fareyCoordinate u j) (fareyCoordinate v j)
        (fareyCoordinate z j) (fareyCoordinate e j)) ≤
      ((q₄ : ℝ) ^ (2*d₄-t₄) *
          (((199/200 : ℝ) * Real.sqrt q₄) ^ (t₄-t₃))) *
        (((q₃ : ℝ) ^ (2*d₃-t₃) *
            (((199/200 : ℝ) * Real.sqrt (q₃*q₄)) ^ (t₃-t₂))) *
          (((q₂ : ℝ) ^ (2*d₂-t₂) *
              (((199/200 : ℝ) * Real.sqrt (q₂*(q₃*q₄))) ^ (t₂-t₁))) *
            ((q₁ : ℝ) ^ (2*d₁-t₁) *
              (((199/200 : ℝ) * Real.sqrt (q₁*(q₂*(q₃*q₄)))) ^ t₁)))) := by
  have hh := polynomial_large_sieve_four d₁ d₂ d₃ d₄ t₁ t₂ t₃ t₄
    ht₁ ht₂ ht₃ h₁ h₂ h₃ h₄
    (fun _ => fourierFourProfile p)
    (fun _ _ _ _ _ _ => norm_nonneg _) (by positivity) (by positivity) (by positivity)
    (fun _ _ _ a b c => marginal_four h hprod a b c)
    (fun _ _ _ a b => marginal_three h hc₃ hprod a b)
    (fun _ _ _ a => marginal_two h hc₃ hc₂ hprod a)
    (fun _ _ => fourPrime_quadruple_coordinate_sum h hc₃ hc₂ hc₁ hprod)
  simpa only [ZMod.card] using hh

private theorem four_sqrt_constants (α x₁ x₂ x₃ x₄ : ℝ)
    (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hx₃ : 0 ≤ x₃) (hx₄ : 0 ≤ x₄)
    {d₁ d₂ d₃ d₄ : ℕ} (hd₁ : d₁ ≤ d₂) (hd₂ : d₂ ≤ d₃) (hd₃ : d₃ ≤ d₄) :
    (α*Real.sqrt x₄)^(2*d₄-2*d₃) *
      ((α*Real.sqrt (x₃*x₄))^(2*d₃-2*d₂) *
        ((α*Real.sqrt (x₂*(x₃*x₄)))^(2*d₂-2*d₁) *
          (α*Real.sqrt (x₁*(x₂*(x₃*x₄))))^(2*d₁))) =
      α^(2*d₄) * (x₁^d₁*(x₂^d₂*(x₃^d₃*x₄^d₄))) := by
  have hp (x : ℝ) (hx : 0 ≤ x) (e : ℕ) :
      (α*Real.sqrt x)^(2*e) = α^(2*e)*x^e := by
    rw [mul_pow,pow_mul (Real.sqrt x) 2 e,Real.sq_sqrt hx]
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hd₁
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hd₂
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hd₃
  have h₄ : 2*(d₁+a+b+c)-2*(d₁+a+b)=2*c := by omega
  have h₃ : 2*(d₁+a+b)-2*(d₁+a)=2*b := by omega
  have h₂ : 2*(d₁+a)-2*d₁=2*a := by omega
  rw [h₄,h₃,h₂,hp x₄ hx₄,hp (x₃*x₄) (mul_nonneg hx₃ hx₄),
    hp (x₂*(x₃*x₄)) (mul_nonneg hx₂ (mul_nonneg hx₃ hx₄)),
    hp (x₁*(x₂*(x₃*x₄))) (mul_nonneg hx₁ (mul_nonneg hx₂ (mul_nonneg hx₃ hx₄)))]
  simp only [Nat.mul_add,pow_add,mul_pow]
  ring

/-- The simultaneous Fourier sum over four reduced polynomial fractions. -/
def fourFareySum {L : ℕ} (p : Fin L → ℝ) (q₁ q₂ q₃ q₄ : ℕ)
    [Fact q₁.Prime] [Fact q₂.Prime] [Fact q₃.Prime] [Fact q₄.Prime]
    (d₁ d₂ d₃ d₄ n : ℕ) : ℝ :=
  ∑ u : FareyPair (ZMod q₁) d₁, ∑ v : FareyPair (ZMod q₂) d₂,
    ∑ z : FareyPair (ZMod q₃) d₃, ∑ e : FareyPair (ZMod q₄) d₄,
      ∏ j ∈ range n, fourierFourProfile p (fareyCoordinate u j) (fareyCoordinate v j)
        (fareyCoordinate z j) (fareyCoordinate e j)

/-- Full-width four-prime averaging has geometric decay after the natural normalization. -/
theorem fourPrime_farey_normalized_four {L q₁ q₂ q₃ q₄ : ℕ}
    [Fact q₁.Prime] [Fact q₂.Prime] [Fact q₃.Prime] [Fact q₄.Prime]
    {p : Fin L → ℝ} (h : Fourier26.FourierTest p)
    (hc₃ : q₃.Coprime q₄) (hc₂ : q₂.Coprime (q₃*q₄))
    (hc₁ : q₁.Coprime (q₂*(q₃*q₄))) (hprod : q₁*(q₂*(q₃*q₄))=210)
    {d₁ d₂ d₃ d₄ : ℕ} (hd₁ : d₁ ≤ d₂) (hd₂ : d₂ ≤ d₃) (hd₃ : d₃ ≤ d₄) :
    fourFareySum p q₁ q₂ q₃ q₄ d₁ d₂ d₃ d₄ (2*d₄) /
      ((q₁ : ℝ)^d₁*((q₂ : ℝ)^d₂*((q₃ : ℝ)^d₃*(q₄ : ℝ)^d₄))) ≤
      (199/200 : ℝ)^(2*d₄) := by
  have hq₁ : 0 < (q₁ : ℝ) := Nat.cast_pos.mpr (Fact.out : q₁.Prime).pos
  have hq₂ : 0 < (q₂ : ℝ) := Nat.cast_pos.mpr (Fact.out : q₂.Prime).pos
  have hq₃ : 0 < (q₃ : ℝ) := Nat.cast_pos.mpr (Fact.out : q₃.Prime).pos
  have hq₄ : 0 < (q₄ : ℝ) := Nat.cast_pos.mpr (Fact.out : q₄.Prime).pos
  have hden : 0 < (q₁ : ℝ)^d₁*((q₂ : ℝ)^d₂*((q₃ : ℝ)^d₃*(q₄ : ℝ)^d₄)) := by
    positivity
  apply (div_le_iff₀ hden).mpr
  have hh := fourPrime_farey_average h hc₃ hc₂ hc₁ hprod
    d₁ d₂ d₃ d₄ (2*d₁) (2*d₂) (2*d₃) (2*d₄)
    (Nat.mul_le_mul_left 2 hd₁) (Nat.mul_le_mul_left 2 hd₂) (Nat.mul_le_mul_left 2 hd₃)
    le_rfl le_rfl le_rfl le_rfl
  have he := four_sqrt_constants (199/200) (q₁ : ℝ) (q₂ : ℝ) (q₃ : ℝ) (q₄ : ℝ)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    hd₁ hd₂ hd₃
  simpa only [fourFareySum,Nat.sub_self,pow_zero,one_mul,Nat.cast_mul,he] using hh

/-- All longer products satisfy the same normalized four-prime L1 estimate. -/
theorem fourPrime_farey_normalized_four_long {L q₁ q₂ q₃ q₄ : ℕ}
    [Fact q₁.Prime] [Fact q₂.Prime] [Fact q₃.Prime] [Fact q₄.Prime]
    {p : Fin L → ℝ} (hp : ∀ j, 0 ≤ p j) (hs : ∑ j, p j = 1)
    (h : Fourier26.FourierTest p)
    (hc₃ : q₃.Coprime q₄) (hc₂ : q₂.Coprime (q₃*q₄))
    (hc₁ : q₁.Coprime (q₂*(q₃*q₄))) (hprod : q₁*(q₂*(q₃*q₄))=210)
    {d₁ d₂ d₃ d₄ n : ℕ} (hd₁ : d₁ ≤ d₂) (hd₂ : d₂ ≤ d₃) (hd₃ : d₃ ≤ d₄)
    (hn : 2*d₄ ≤ n) :
    fourFareySum p q₁ q₂ q₃ q₄ d₁ d₂ d₃ d₄ n /
      ((q₁ : ℝ)^d₁*((q₂ : ℝ)^d₂*((q₃ : ℝ)^d₃*(q₄ : ℝ)^d₄))) ≤
      (199/200 : ℝ)^(2*d₄) := by
  apply le_trans _ (fourPrime_farey_normalized_four h hc₃ hc₂ hc₁ hprod hd₁ hd₂ hd₃)
  apply div_le_div_of_nonneg_right _ (by positivity)
  unfold fourFareySum
  apply sum_le_sum
  intro u _
  apply sum_le_sum
  intro v _
  apply sum_le_sum
  intro z _
  apply sum_le_sum
  intro e _
  exact prod_le_prod_of_subset_of_le_one (range_mono hn) (fun _ _ => norm_nonneg _)
    (fun _ _ _ => intervalFourier_norm_le_one hp hs _)

private theorem four_capped_constants (α x₁ x₂ x₃ x₄ : ℝ)
    (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hx₃ : 0 ≤ x₃) (hx₄ : 0 ≤ x₄)
    {d₁ d₂ d₃ d₄ c₁ c₂ c₃ c₄ : ℕ}
    (hc₁ : c₁ ≤ d₁) (hc₂ : c₂ ≤ d₂) (hc₃ : c₃ ≤ d₃) (hc₄ : c₄ ≤ d₄)
    (h₁ : c₁ ≤ c₂) (h₂ : c₂ ≤ c₃) (h₃ : c₃ ≤ c₄) :
    (x₄^(2*d₄-2*c₄) * (α*Real.sqrt x₄)^(2*c₄-2*c₃)) *
      ((x₃^(2*d₃-2*c₃) * (α*Real.sqrt (x₃*x₄))^(2*c₃-2*c₂)) *
        ((x₂^(2*d₂-2*c₂) * (α*Real.sqrt (x₂*(x₃*x₄)))^(2*c₂-2*c₁)) *
          (x₁^(2*d₁-2*c₁) * (α*Real.sqrt (x₁*(x₂*(x₃*x₄))))^(2*c₁)))) =
    (α^(2*c₄) * (x₁^(d₁-c₁)*(x₂^(d₂-c₂)*(x₃^(d₃-c₃)*x₄^(d₄-c₄))))) *
      (x₁^d₁*(x₂^d₂*(x₃^d₃*x₄^d₄))) := by
  have hp (x : ℝ) (d c : ℕ) (hc : c ≤ d) :
      x^(2*d-2*c)*x^c=x^(d-c)*x^d := by
    rw [← pow_add,← pow_add]
    congr 1
    omega
  have he := four_sqrt_constants α x₁ x₂ x₃ x₄ hx₁ hx₂ hx₃ hx₄ h₁ h₂ h₃
  calc
    _ = (x₁^(2*d₁-2*c₁)*(x₂^(2*d₂-2*c₂)*(x₃^(2*d₃-2*c₃)*x₄^(2*d₄-2*c₄)))) *
        ((α*Real.sqrt x₄)^(2*c₄-2*c₃) *
          ((α*Real.sqrt (x₃*x₄))^(2*c₃-2*c₂) *
            ((α*Real.sqrt (x₂*(x₃*x₄)))^(2*c₂-2*c₁) *
              (α*Real.sqrt (x₁*(x₂*(x₃*x₄))))^(2*c₁)))) := by ring
    _ = _ := by
      rw [he]
      calc
        _ = α^(2*c₄) * ((x₁^(2*d₁-2*c₁)*x₁^c₁) *
            ((x₂^(2*d₂-2*c₂)*x₂^c₂) *
              ((x₃^(2*d₃-2*c₃)*x₃^c₃)*(x₄^(2*d₄-2*c₄)*x₄^c₄)))) := by ring
        _ = _ := by
          rw [hp x₁ d₁ c₁ hc₁,hp x₂ d₂ c₂ hc₂,hp x₃ d₃ c₃ hc₃,hp x₄ d₄ c₄ hc₄]
          ring

/-- The exact capped-width bound, before replacing the four degree gaps by their maximum. -/
theorem fourPrime_farey_capped {L q₁ q₂ q₃ q₄ : ℕ}
    [Fact q₁.Prime] [Fact q₂.Prime] [Fact q₃.Prime] [Fact q₄.Prime]
    {p : Fin L → ℝ} (h : Fourier26.FourierTest p)
    (hc₃ : q₃.Coprime q₄) (hc₂ : q₂.Coprime (q₃*q₄))
    (hc₁ : q₁.Coprime (q₂*(q₃*q₄))) (hprod : q₁*(q₂*(q₃*q₄))=210)
    {d₁ d₂ d₃ d₄ : ℕ} (hd₁ : d₁ ≤ d₂) (hd₂ : d₂ ≤ d₃) (hd₃ : d₃ ≤ d₄)
    (M : ℕ) :
    fourFareySum p q₁ q₂ q₃ q₄ d₁ d₂ d₃ d₄ (2*min d₄ M) /
      ((q₁ : ℝ)^d₁*((q₂ : ℝ)^d₂*((q₃ : ℝ)^d₃*(q₄ : ℝ)^d₄))) ≤
      (199/200 : ℝ)^(2*min d₄ M) *
        ((q₁ : ℝ)^(d₁-M)*((q₂ : ℝ)^(d₂-M)*((q₃ : ℝ)^(d₃-M)*(q₄ : ℝ)^(d₄-M)))) := by
  have hq₁ : 0 < (q₁ : ℝ) := Nat.cast_pos.mpr (Fact.out : q₁.Prime).pos
  have hq₂ : 0 < (q₂ : ℝ) := Nat.cast_pos.mpr (Fact.out : q₂.Prime).pos
  have hq₃ : 0 < (q₃ : ℝ) := Nat.cast_pos.mpr (Fact.out : q₃.Prime).pos
  have hq₄ : 0 < (q₄ : ℝ) := Nat.cast_pos.mpr (Fact.out : q₄.Prime).pos
  apply (div_le_iff₀ (by positivity : 0 <
    (q₁ : ℝ)^d₁*((q₂ : ℝ)^d₂*((q₃ : ℝ)^d₃*(q₄ : ℝ)^d₄)))).mpr
  have h₁ : min d₁ M ≤ min d₂ M := min_le_min hd₁ le_rfl
  have h₂ : min d₂ M ≤ min d₃ M := min_le_min hd₂ le_rfl
  have h₃ : min d₃ M ≤ min d₄ M := min_le_min hd₃ le_rfl
  have hh := fourPrime_farey_average h hc₃ hc₂ hc₁ hprod d₁ d₂ d₃ d₄
    (2*min d₁ M) (2*min d₂ M) (2*min d₃ M) (2*min d₄ M)
    (Nat.mul_le_mul_left 2 h₁) (Nat.mul_le_mul_left 2 h₂) (Nat.mul_le_mul_left 2 h₃)
    (Nat.mul_le_mul_left 2 (min_le_left ..)) (Nat.mul_le_mul_left 2 (min_le_left ..))
    (Nat.mul_le_mul_left 2 (min_le_left ..)) (Nat.mul_le_mul_left 2 (min_le_left ..))
  have he := four_capped_constants (199/200) (q₁ : ℝ) (q₂ : ℝ) (q₃ : ℝ) (q₄ : ℝ)
    hq₁.le hq₂.le hq₃.le hq₄.le (min_le_left ..) (min_le_left ..)
    (min_le_left ..) (min_le_left ..) h₁ h₂ h₃
  have hm (d : ℕ) : d-min d M=d-M := by omega
  simpa only [fourFareySum,Nat.cast_mul,he,hm] using hh

/-- The s=1, γ=1/2 four-prime L1 bound with an arbitrary even cutoff 2M.
This is the concrete Fourier-average estimate, not the eventual Galois probability theorem. -/
theorem fourPrime_farey_cutoff_long {L q₁ q₂ q₃ q₄ : ℕ}
    [Fact q₁.Prime] [Fact q₂.Prime] [Fact q₃.Prime] [Fact q₄.Prime]
    {p : Fin L → ℝ} (hp : ∀ j, 0 ≤ p j) (hs : ∑ j, p j = 1)
    (h : Fourier26.FourierTest p)
    (hc₃ : q₃.Coprime q₄) (hc₂ : q₂.Coprime (q₃*q₄))
    (hc₁ : q₁.Coprime (q₂*(q₃*q₄))) (hprod : q₁*(q₂*(q₃*q₄))=210)
    {d₁ d₂ d₃ d₄ n M : ℕ} (hd₁ : d₁ ≤ d₂) (hd₂ : d₂ ≤ d₃) (hd₃ : d₃ ≤ d₄)
    (hn : 2*M ≤ n) :
    fourFareySum p q₁ q₂ q₃ q₄ d₁ d₂ d₃ d₄ n /
      ((q₁ : ℝ)^d₁*((q₂ : ℝ)^d₂*((q₃ : ℝ)^d₃*(q₄ : ℝ)^d₄))) ≤
      (210 : ℝ)^(d₄-M) * (199/200 : ℝ)^(2*min d₄ M) := by
  have hcut := fourPrime_farey_capped h hc₃ hc₂ hc₁ hprod hd₁ hd₂ hd₃ M
  have hlong : fourFareySum p q₁ q₂ q₃ q₄ d₁ d₂ d₃ d₄ n ≤
      fourFareySum p q₁ q₂ q₃ q₄ d₁ d₂ d₃ d₄ (2*min d₄ M) := by
    unfold fourFareySum
    apply sum_le_sum
    intro u _
    apply sum_le_sum
    intro v _
    apply sum_le_sum
    intro z _
    apply sum_le_sum
    intro e _
    exact prod_le_prod_of_subset_of_le_one
      (range_mono ((Nat.mul_le_mul_left 2 (min_le_right d₄ M)).trans hn))
      (fun _ _ => norm_nonneg _) (fun _ _ _ => intervalFourier_norm_le_one hp hs _)
  apply le_trans ((div_le_div_of_nonneg_right hlong (by positivity)).trans hcut)
  rw [mul_comm ((210 : ℝ) ^ (d₄-M))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hp₁ : (q₁ : ℝ)^(d₁-M) ≤ (q₁ : ℝ)^(d₄-M) :=
    pow_le_pow_right₀ (by exact_mod_cast (Fact.out : q₁.Prime).one_lt.le)
      (Nat.sub_le_sub_right (hd₁.trans (hd₂.trans hd₃)) M)
  have hp₂ : (q₂ : ℝ)^(d₂-M) ≤ (q₂ : ℝ)^(d₄-M) :=
    pow_le_pow_right₀ (by exact_mod_cast (Fact.out : q₂.Prime).one_lt.le)
      (Nat.sub_le_sub_right (hd₂.trans hd₃) M)
  have hp₃ : (q₃ : ℝ)^(d₃-M) ≤ (q₃ : ℝ)^(d₄-M) :=
    pow_le_pow_right₀ (by exact_mod_cast (Fact.out : q₃.Prime).one_lt.le)
      (Nat.sub_le_sub_right hd₃ M)
  calc
    _ ≤ (q₁ : ℝ)^(d₄-M)*((q₂ : ℝ)^(d₄-M)*((q₃ : ℝ)^(d₄-M)*(q₄ : ℝ)^(d₄-M))) := by
      apply mul_le_mul hp₁ _ (by positivity) (by positivity)
      apply mul_le_mul hp₂ _ (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_right hp₃ (by positivity)
    _ = ((q₁ : ℝ)*((q₂ : ℝ)*((q₃ : ℝ)*(q₄ : ℝ))))^(d₄-M) := by simp only [mul_pow]
    _ = _ := by
      have he : (q₁ : ℝ)*((q₂ : ℝ)*((q₃ : ℝ)*(q₄ : ℝ)))=210 := by exact_mod_cast hprod
      rw [he]

end TaylorGalois.RandomPolynomial
