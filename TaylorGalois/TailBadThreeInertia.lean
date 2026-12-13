import TaylorGalois.TailBadThreeReduction
import TaylorGalois.TailRamificationMultiplicity

/-! # The exceptional coefficient-prime fiber is tame at three -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace TaylorGalois.Tail
open NumberField Polynomial Finset IntermediateField
open scoped Classical

theorem bad_three_ramification_le_two
    {N k n : ℕ} (hN : 3 ∣ N) (h9N : ¬9 ∣ N) (hk : 0 < k) (hn : k ≤ n)
    (hc : (n+1).Coprime k) (ho : Odd (n+1)) (h3A : 3 ∣ n+1)
    (hs : (ThreeTerm.overQ (integral N k n).reverse).Separable)
    {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]
    [hL : Fact (((ThreeTerm.overQ (integral N k n).reverse).map (algebraMap ℚ L)).Splits)]
    (J : Ideal (𝓞 L)) [J.IsMaximal] (hpJ : (3:𝓞 L)∈J)
    (β : (ThreeTerm.overQ (integral N k n).reverse).rootSet L)
    (hu : (ThreeTerm.integralRoot (integral_reverse_monic N hk hn) β)^(n-k)*
      (((((n+1)/3:ℕ):𝓞 L))*(ThreeTerm.integralRoot (integral_reverse_monic N hk hn) β)^k+
        ((N/3:ℕ):𝓞 L)*(n+1-k:ℕ)) ∈ J) :
    (J.under (𝓞 ℚ⟮(β:L)⟯)).ramificationIdx ℤ ≤ 2 := by
  let f := (integral N k n).reverse
  have hm : f.Monic := integral_reverse_monic N hk hn
  let F := 𝓞 L ⧸ J
  let : Field F := Ideal.Quotient.field J
  let ρ : 𝓞 L →+* F := Ideal.Quotient.mk J
  let : CharP F 3 := (CharP.charP_iff_prime_eq_zero Nat.prime_three).mpr (by
    rw [←map_natCast ρ (3:ℕ),Ideal.Quotient.eq_zero_iff_mem]
    exact hpJ)
  let r : (ThreeTerm.overQ f).rootSet L → F := fun i => ρ (ThreeTerm.integralRoot hm i)
  let x := r β
  have hfac : f.map (algebraMap ℤ F) = ∏ i, (X-C (r i)) := by
    have ha : ρ.comp (algebraMap ℤ (𝓞 L)) = algebraMap ℤ F := by ext; simp
    rw [←ha,←Polynomial.map_map,ThreeTerm.integral_factor hm hs hL.out,Polynomial.map_prod]
    simp only [Polynomial.map_sub,map_X,map_C,r]
  have heval : eval x (f.map (algebraMap ℤ F))=0 := by
    rw [hfac,eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ β)
    simp only [eval_sub,eval_X,eval_C,x,sub_self]
  have hx : x^(n+1)=1 := by
    have h := congrArg (eval x) (positive_mod_three_of_dvd hN hn F)
    change eval x (f.map (algebraMap ℤ F)*(X-1)) = _ at h
    rw [eval_mul,heval,zero_mul] at h
    have he : 0=x^(n+1)-1 := by
      simpa only [eval_sub,eval_pow,eval_X,eval_one] using h
    exact sub_eq_zero.mp he.symm
  have hx0 : x≠0 := by intro h; rw [h,zero_pow (by omega)] at hx; exact zero_ne_one hx
  have hub : (((n+1)/3:ℕ):F)*x^k+((N/3:ℕ):F)*(n+1-k:ℕ)=0 := by
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr hu
    change ρ _ = 0 at h
    simp only [map_mul,map_pow,map_add,map_natCast] at h
    change x^(n-k)*(_)=0 at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hx0)
  obtain ⟨h9,hx1⟩ := bad_three_bracket ho hc (by omega : k≤n+1) h3A hN h9N hx hub
  have he := ramification_le_rootMultiplicity hm hs Nat.prime_three J hpJ β
  change _ ≤ (f.map (algebraMap ℤ F)).rootMultiplicity x at he
  rw [hx1,positive_bad_three_rootMultiplicity_one hN hk hn h3A h9 F] at he
  exact he

end TaylorGalois.Tail
