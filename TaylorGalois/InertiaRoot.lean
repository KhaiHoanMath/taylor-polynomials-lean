import TaylorGalois.InertiaPeriod
import TaylorGalois.InertiaSlopes
import TaylorGalois.InertiaCycles
import TaylorGalois.CentralSign

/-!
# The two-cycle element on the actual root set

We work in the splitting field of the polynomial on whose roots the group
acts. We allow a change of variables identifying roots of a second, rational
polynomial with a subset of these roots, provided the map commutes with
automorphisms. This includes the affine change for binomial sections.
-/

open Polynomial NumberField IsDedekindDomain Equiv
open TaylorGalois.Reciprocal
open scoped Classical

namespace TaylorGalois.Inertia

section

variable {K : Type*} [Field K] [NumberField K] {p j e : ℕ} [hp : Fact p.Prime]
    {f : ℚ[X]}

private theorem edge_roots (h : TwoEdge (pOrder p) f j)
    (P : HeightOneSpectrum (𝓞 K)) (hP : ∀ m : ℕ, (m : 𝓞 K) ∈ P.asIdeal ↔ p ∣ m)
    (he : 0 < e) (hv : (orderOfValuation (P.valuation K)).val (p : K) = e)
    (hs : (f.map (algebraMap ℚ K)).Splits) :
    let g := f.map (algebraMap ℚ K)
    let v := orderOfValuation (P.valuation K)
    (∃ x, g.IsRoot x ∧ x ≠ 0 ∧ 0 < v.val x ∧ j * (v.val x).natAbs = e) ∧
    (j < f.natDegree → ∃ y, g.IsRoot y ∧ y ≠ 0 ∧ v.val y < 0 ∧
      (f.natDegree - j) * (v.val y).natAbs = e) := by
  intro g v
  have hv' (i : ℕ) (hi : f.coeff i ≠ 0) :
      v.val (g.coeff i) = (e : ℤ) * (pOrder p).val (f.coeff i) := by
    rw [show g = f.map (algebraMap ℚ K) from rfl, coeff_map]
    change (orderOfValuation (P.valuation K)).val (f.coeff i : K) =
      (e : ℤ) * padicValRat p (f.coeff i)
    rw [scaled_order K P hp.out hP _ hi, hv]
  have hn (i : ℕ) : g.coeff i ≠ 0 ↔ f.coeff i ≠ 0 := by simp [g]
  have hc := (hn 0).mpr h.constant_ne
  have hj := (hn j).mpr h.special_ne
  have hv₀ : v.val (g.coeff 0) = 0 := by rw [hv' 0 h.constant_ne, h.constant_val, mul_zero]
  have hvj : v.val (g.coeff j) = -(e:ℤ) := by rw [hv' j h.special_ne, h.special_val, mul_neg_one]
  have hi (i : ℕ) (hne : i ≠ j) (hci : g.coeff i ≠ 0) : 0 ≤ v.val (g.coeff i) := by
    have hfi := (hn i).mp hci
    rw [hv' i hfi]
    exact mul_nonneg (Int.natCast_nonneg _) (h.integral i hne hfi)
  refine ⟨positive_slope v hs he hc hv₀ hj hvj hi, fun hjn => ?_⟩
  have hd : g.natDegree = f.natDegree := natDegree_map _
  have hgl : g.leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr fun hz => hc (by rw [hz, coeff_zero])
  have hvl : v.val g.leadingCoeff = 0 := by
    have hf : f.coeff f.natDegree ≠ 0 := by
      rw [coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr h.ne_zero
    rw [← coeff_natDegree, hd, hv' f.natDegree hf]
    have hnn := h.integral f.natDegree hjn.ne' hf
    rw [coeff_natDegree] at hnn ⊢
    rw [le_antisymm h.leading_nonpos hnn, mul_zero]
  rw [← hd]
  exact negative_slope (P.valuation K) hs he hgl hvl hj hvj hi

end

section

variable {F K : Type*} [Field F] [NumberField F] [Field K] [NumberField K]
    [Algebra F K] [IsGalois F K] {p j : ℕ} [hp : Fact p.Prime] {f : ℚ[X]}

private theorem cycleType_of_edge (h : TwoEdge (pOrder p) f j)
    (hu : ∀ Q : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∉ Q.asIdeal ^ 2)
    (hs : (f.map (algebraMap ℚ K)).Splits) (ht : ¬p ∣ Nat.card Gal(K/F))
    (g : F[X]) [Fact ((g.map (algebraMap F K)).Splits)] (hd : g.natDegree ≤ f.natDegree)
    (u : K → K) (hinj : Function.Injective u)
    (hcomm : ∀ (τ : Gal(K/F)) x, τ (u x) = u (τ x))
    (hr : ∀ x, (f.map (algebraMap ℚ K)).IsRoot x → u x ∈ g.rootSet K) :
    ∃ δ ∈ (Gal.galActionHom g K).range, δ.cycleType = part j + part (f.natDegree - j) := by
  obtain ⟨P,hP⟩ := prime_above K hp.out
  have ht' := (hP (Nat.card Gal(K/F))).not.mpr ht
  obtain ⟨σ,hσ⟩ := exists_generator P hp.out ((hP p).mpr (dvd_refl p)) hu ht'
  let v := orderOfValuation (P.valuation K)
  obtain ⟨⟨x,hxr,hx,hvx,hex⟩,hneg⟩ := edge_roots h P hP (orderOf_pos σ) hσ hs
  let δ := Gal.galActionHom g K (Gal.restrict g K (σ : Gal(K/F)))
  have happly (a : g.rootSet K) (t : ℕ) : ↑((δ ^ t) a) = ((σ : Gal(K/F)) ^ t) a := by
    unfold δ
    rw [← map_pow, ← map_pow, Gal.galActionHom_restrict]
  have hret {z : K} {d : ℕ} (hz : z ≠ 0) (he : d * (v.val z).natAbs = orderOf σ)
      (hzr : u z ∈ g.rootSet K) (t : ℕ) (heq : (δ ^ t) ⟨u z,hzr⟩ = ⟨u z,hzr⟩) :
      d ∣ t := by
    apply dvd_period P ht' σ hz he
    apply hinj
    rw [← hcomm, ← show ↑((δ ^ t) ⟨u z,hzr⟩) = ((σ : Gal(K/F)) ^ t) (u z) from
      happly ⟨u z,hzr⟩ t, heq]
  have hc : Nat.card (g.rootSet K) ≤ f.natDegree := by
    rw [Nat.card_coe_set_eq]
    exact (g.ncard_rootSet_le K).trans hd
  refine ⟨δ, ⟨_, rfl⟩, ?_⟩
  rcases h.special_le.eq_or_lt with hj|hj
  · rw [← hj, Nat.sub_self, show part 0 = 0 by simp [part], add_zero]
    exact cycleType_one_orbit δ _ (hc.trans hj.ge) (hret hx hex (hr x hxr))
  obtain ⟨y,hyr,hy,hvy,hey⟩ := hneg hj
  refine cycleType_two_orbits δ _ _ (by omega) ?_
    (hret hx hex (hr x hxr)) (hret hy hey (hr y hyr))
  intro hxy
  obtain ⟨t,_,_,ht⟩ := Perm.SameCycle.exists_pow_eq δ hxy
  have hxy' : ((σ : Gal(K/F)) ^ t) x = y := by
    apply hinj
    rw [← hcomm, ← show ↑((δ ^ t) ⟨u x,hr x hxr⟩) = ((σ : Gal(K/F)) ^ t) (u x) from
      happly ⟨u x,hr x hxr⟩ t, ht]
  have hv := val_apply P (σ ^ t) hx
  rw [Subgroup.coe_pow, hxy'] at hv
  exact (hvy.trans hvx).ne hv

end


variable {F : Type*} [Field F] [NumberField F] {p j : ℕ} [hp : Fact p.Prime] {f : ℚ[X]}

/-- The cycle type in the image for any equivariant change of variables.
The case j = n gives a single orbit of length n. -/
theorem image_cycleType (h : TwoEdge (pOrder p) f j) (hl : f.natDegree < p)
    (hu : ∀ Q : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∉ Q.asIdeal ^ 2)
    (g : F[X]) (hd : g.natDegree ≤ f.natDegree)
    (hs : (f.map (algebraMap ℚ g.SplittingField)).Splits)
    (u : g.SplittingField → g.SplittingField) (hinj : Function.Injective u)
    (hcomm : ∀ (τ : Gal(g.SplittingField/F)) x, τ (u x) = u (τ x))
    (hr : ∀ x, (f.map (algebraMap ℚ g.SplittingField)).IsRoot x → u x ∈ g.rootSet g.SplittingField) :
    ∃ δ ∈ Central.image g, δ.cycleType = part j + part (f.natDegree - j) := by
  let K := g.SplittingField
  have : NumberField K := NumberField.of_module_finite F K
  have : Normal F K := SplittingField.instNormal g
  have : IsGalois F K := isGalois_iff.mpr ⟨inferInstance, inferInstance⟩
  let : Fact ((g.map (algebraMap F K)).Splits) := ⟨SplittingField.splits g⟩
  have ht : ¬ p ∣ Nat.card Gal(K/F) := by
    intro hdiv
    have hdvd : Nat.card Gal(K/F) ∣ Nat.card (Perm (g.rootSet K)) :=
      Subgroup.card_dvd_of_injective _ (Gal.galActionHom_injective g K)
    rw [Nat.card_perm] at hdvd
    have hp' := hp.out.dvd_factorial.mp (hdiv.trans hdvd)
    rw [Nat.card_coe_set_eq] at hp'
    exact hl.not_ge (hp'.trans ((g.ncard_rootSet_le K).trans hd))
  exact cycleType_of_edge h hu hs ht g hd u hinj hcomm hr

/-- Local inertia for a rational polynomial over an arbitrary number
field unramified at p. No separability or irreducibility input is needed. -/
theorem twoEdge_cycles (h : TwoEdge (pOrder p) f j) (hl : f.natDegree < p)
    (hu : ∀ Q : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∉ Q.asIdeal ^ 2)
    {g : F[X]} (hg : f.map (Rat.castHom F) = g) :
    ∃ δ ∈ Central.image g, δ.cycleType = part j + part (f.natDegree - j) := by
  let K := g.SplittingField
  have hd : g.natDegree = f.natDegree := by rw [← hg, natDegree_map]
  have hm : g.map (algebraMap F K) = f.map (algebraMap ℚ K) := by
    refine (congrArg (Polynomial.map (algebraMap F K)) hg.symm).trans ?_
    rw [map_map, show (algebraMap F K).comp (Rat.castHom F) =
      algebraMap ℚ K from Subsingleton.elim _ _]
  have hs : (f.map (algebraMap ℚ K)).Splits := hm ▸ SplittingField.splits g
  apply image_cycleType h hl hu g hd.le hs id Function.injective_id (by intros; rfl)
  intro x hx
  have hne : g ≠ 0 := by rw [← hg]; exact (map_ne_zero h.ne_zero)
  rw [id, mem_rootSet_of_ne hne, aeval_def, eval₂_eq_eval_map, hm]
  exact hx

omit hp in
/-- The local theorem specialized to the reciprocal rows in Theorem B. -/
theorem witness_cycles {a : ℤ} {b n : ℕ} (w : Witness a b n p j)
    {u : ℕ → ℚ} (hnz : ∀ i ≤ n, u i ≠ 0) (hv : ∀ i ≤ n, padicValRat p (u i) = 0)
    (hu : ∀ Q : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∉ Q.asIdeal ^ 2) :
    ∃ δ ∈ Central.image ((row a b n u).map (Rat.castHom F)),
      δ.cycleType = part j + part (n - j) := by
  have : Fact p.Prime := ⟨w.prime⟩
  simpa only [w.degree hnz] using
    twoEdge_cycles (w.twoEdge hnz hv) (by rw [w.degree hnz]; exact w.large) hu rfl

end TaylorGalois.Inertia
