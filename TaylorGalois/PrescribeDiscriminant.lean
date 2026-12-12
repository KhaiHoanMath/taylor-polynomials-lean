import TaylorGalois.PrescribeDifferences

/-!
# A squarefree polynomial for the product of root differences

After removing the prescribed root, the discriminant product is still
squarefree. The factor removed from the full product is exactly the
square of the derivative at the prescribed root, up to sign.
-/

noncomputable section
namespace TaylorGalois.Prescription.Specialization
open Polynomial Filter Topology Finset
open TaylorGalois.Hutchinson.Morse

variable {g h : ℂ[X]} {p m : ℕ} {b : Prop} [Decidable b] {Q : ℂ → ℂ[X]}

def indices (g : ℂ[X]) (b : Prop) [Decidable b] : Finset ℂ :=
  if b then g.roots.toFinset.erase 0 else g.roots.toFinset

theorem indices_subset : indices g b ⊆ g.roots.toFinset := by
  unfold indices
  split
  · exact erase_subset _ _
  · exact Subset.rfl

theorem indices_card (hs : SimpleZeros g) (hh : h.eval 0 = 0) (hpt : b → h = g) :
    (indices g b).card = g.natDegree - (if b then 1 else 0) := by
  unfold indices
  split
  · next hb =>
      have hz : (0:ℂ) ∈ g.roots.toFinset :=
        Multiset.mem_toFinset.mpr ((mem_roots hs.ne_zero).mpr (by rw [← hpt hb];exact hh))
      rw [card_erase_of_mem hz,hs.card]
  · rw [hs.card,Nat.sub_zero]

private theorem difference_factor (hg : IsMorse g) (hs : SimpleZeros g) (hh : h.eval 0 = 0)
    (hpt : b → h = g)
    (hq : ∀ y ∈ criticalSet g, (diagonal b y)^2 * Q y = C (g.eval y) - h) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ (z : ℂ) (u : ℂ → ℂ), Set.InjOn u g.roots.toFinset →
      linearProduct g.roots.toFinset u = g - C (h.eval z) → (b → u 0 = z) →
      differences (indices g b) u = c * ∏ y ∈ criticalSet g, (Q y).eval z := by
  let I := g.roots.toFinset
  let Y := criticalSet g
  let l := g.derivative.leadingCoeff
  let c := (l*(-1:ℂ)^Y.card)^I.card
  have hl : l ≠ 0 := leadingCoeff_ne_zero.mpr
    (derivative_ne_zero.mpr (by have := hg.degree_ge;omega))
  have hc : c ≠ 0 := pow_ne_zero _ (mul_ne_zero hl
    (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))
  have H (z : ℂ) (u : ℂ → ℂ) (he : linearProduct I u = g - C (h.eval z)) :
      differences I u = c * ((∏ y ∈ Y, (diagonal b y).eval z)^2 *
        ∏ y ∈ Y, (Q y).eval z) := by
    rw [differences_critical (criticalFactorization hg) he]
    unfold c
    congr 1
    rw [← prod_pow,← prod_mul_distrib]
    exact prod_congr rfl fun y hy => by
      rw [← eval_pow,← eval_mul,hq y hy,eval_sub,eval_C]
  by_cases hB : b
  · let a := (-1:ℂ)^(I.card-1) * l^2
    have ha : a ≠ 0 := mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (pow_ne_zero _ hl)
    have hz : (0:ℂ) ∈ I :=
      Multiset.mem_toFinset.mpr ((mem_roots hs.ne_zero).mpr (by rw [← hpt hB];exact hh))
    refine ⟨c/a,div_ne_zero hc ha,?_⟩
    intro z u hin he hu
    let v := ∏ y ∈ Y, (z-y)
    have hd : (linearProduct I u).derivative.eval (u 0) = l * v := by
      rw [he,derivative_sub,derivative_C,sub_zero,hu hB]
      have hder := criticalFactorization hg
      change g.derivative = C l * linearProduct Y id at hder
      rw [hder,eval_mul,eval_C,linearProduct,eval_prod]
      simp [v]
    have hv : v ≠ 0 := right_ne_zero_of_mul
      (hd ▸ derivative_ne_zero_on_roots hin hz)
    have HH := H z u he
    rw [differences_erase hz,hd] at HH
    simp only [diagonal,if_pos hB,eval_sub,eval_X,eval_C] at HH
    rw [indices,if_pos hB]
    apply mul_left_cancel₀ (mul_ne_zero ha (pow_ne_zero 2 hv))
    calc
      _ = (-1:ℂ)^(I.card-1) * (l*v)^2 * differences (I.erase 0) u := by
        change a * v^2 * differences (I.erase 0) u = _
        unfold a
        ring
      _ = c * (v^2 * ∏ y ∈ Y, (Q y).eval z) := HH
      _ = _ := by field_simp; rfl
  · refine ⟨c,hc,?_⟩
    intro z u _ he _
    simpa only [indices,diagonal,if_neg hB,eval_one,prod_const_one,one_pow,one_mul]
      using H z u he

/-- Squarefree discriminant as a polynomial in the specializing parameter.
Its zero set is controlled by the critical values in the original pencil. -/
theorem difference_polynomial (hg : IsMorse g) (hs : SimpleZeros g) (hh : h.eval 0 = 0)
    (hd : 0 < h.natDegree) (hc : CriticalSeparation g h b)
    (hpt : b → h = g ∧ m = p) (hb : m*g.natDegree = p*h.natDegree) (hp : 0 < p)
    {L : ℂ} (hL : L ≠ 0) :
    ∃ D : ℂ[X], SimpleZeros D ∧
      (∀ t, D.eval t = 0 → t ≠ 0 ∧ h.eval (-(t⁻¹^p)) ∈ criticalValues g) ∧
      ∀ (t : ℂ) (u : ℂ → ℂ), t ≠ 0 → Set.InjOn u g.roots.toFinset →
        linearProduct g.roots.toFinset u = g - C (h.eval (-(t⁻¹^p))) →
        (b → u 0 = -(t⁻¹^p)) →
        differences (indices g b) (fun i => L*t^m*u i) = D.eval t := by
  let Y := criticalSet g
  have hQ (y : ℂ) (hy : y ∈ Y) := reduced_critical hd hc (fun h => (hpt h).1)
    y (criticalSet_eval hy)
  choose! Q hsQ hdQ heQ using hQ
  obtain ⟨c,hcn,hc'⟩ := difference_factor hg hs hh (fun h => (hpt h).1) heQ
  let N := ((indices g b).card-1)*(indices g b).card
  let d := h.natDegree - (if b then 2 else 0)
  have hN : m*N = (p*d)*Y.card := by
    unfold N d Y
    rw [indices_card hs hh (fun h => (hpt h).1),criticalSet_card hg]
    by_cases hB : b
    · rw [if_pos hB,if_pos hB,(hpt hB).1,(hpt hB).2,Nat.sub_sub]
      ring
    · rw [if_neg hB,if_neg hB,Nat.sub_zero,Nat.sub_zero,← hb]
      ring
  have he (y : ℂ) (hy : y ∈ Y) (t : ℂ) (ht : (pullback (Q y) p).eval t = 0) :
      t ≠ 0 ∧ g.eval y = h.eval (-(t⁻¹^p)) := by
    have hn : t ≠ 0 := fun h => pullback_nonzero (hsQ y hy).ne_zero hp (h ▸ ht)
    rw [pullback_eval _ hn] at ht
    have hz := (mul_eq_zero.mp ht).resolve_left (pow_ne_zero _ hn)
    refine ⟨hn,sub_eq_zero.mp ?_⟩
    rw [← eval_C (a:=g.eval y) (x:=-(t⁻¹^p)),← eval_sub,← heQ y hy,eval_mul,hz,mul_zero]
  have hl : L^N * c ≠ 0 := mul_ne_zero (pow_ne_zero _ hL) hcn
  refine ⟨C (L^N * c) * ∏ y ∈ Y, pullback (Q y) p,?_,?_,?_⟩
  · apply (SimpleZeros.const hl).mul
    · apply SimpleZeros.prod _ _ (fun y hy => (hsQ y hy).pull hp)
      intro y hy z hz hne t hty htz
      exact hne (hg.inj _ _ (criticalSet_eval hy) (criticalSet_eval hz)
        ((he y hy _ hty).2.trans (he z hz _ htz).2.symm))
    · intro t h
      rw [eval_C] at h
      exact (hl h).elim
  · intro t ht
    rw [eval_mul,eval_C,eval_prod] at ht
    obtain ⟨y,hy,hty⟩ := prod_eq_zero_iff.mp ((mul_eq_zero.mp ht).resolve_left hl)
    exact ⟨(he y hy _ hty).1,y,criticalSet_eval hy,(he y hy _ hty).2⟩
  · intro t u ht hin he hu
    have hz : (∏ y ∈ Y, (pullback (Q y) p).eval t) =
        ∏ y ∈ Y, t^(p*d) * (Q y).eval (-(t⁻¹^p)) := by
      exact prod_congr rfl fun y hy => by rw [pullback_eval _ ht,hdQ y hy]
    rw [differences_scale,hc' _ _ hin he hu,eval_mul,eval_C,eval_prod,hz,prod_mul_distrib,
      prod_const,← pow_mul,← hN,pow_mul t m N,mul_pow L (t^m)]
    change (L^N * (t^m)^N) * (c * ∏ y ∈ Y, (Q y).eval (-(t⁻¹^p))) = _
    unfold Y
    ring

end TaylorGalois.Prescription.Specialization
