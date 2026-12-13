import TaylorGalois.FactorialNewtonDegree
import TaylorGalois.TailNewtonRootCount
import TaylorGalois.NewtonOrder

/-!
# Galois order divisibility from an arbitrary Newton edge

The edge may be internal. A nontrivial edge in a split polynomial has a
root of the corresponding valuation. Scaling the rational valuation by
the ramification index then gives prime divisibility of the Galois order.
-/

noncomputable section
namespace TaylorGalois.Factorial
open Polynomial Finset Reciprocal Tail NumberField
open scoped Classical

variable {K : Type*} [Field K] {v : DiscreteOrder K} {a b : ℤ}

/-- Every nontrivial Newton edge has a root of its slope in a splitting field. -/
theorem exists_root_on_edge {f : K[X]} (ha : 0 < a) (hs : f.Splits)
    (h0 : f.coeff 0 ≠ 0) {l r : ℕ} {w : ℤ}
    (h : WeightInterval v (a := a) (b := b) f l r w) (hlr : l < r) :
    ∃ x : K, f.IsRoot x ∧ x ≠ 0 ∧ a*v.val x=b := by
  classical
  generalize hd : f.natDegree=d
  induction d using Nat.strong_induction_on generalizing f l r w with
  | h d ih =>
    have hf : f ≠ 0 := fun hz => h0 (by simp [hz])
    have hd0 : f.natDegree ≠ 0 := by
      have hh := le_natDegree_of_ne_zero h.right_ne
      omega
    obtain ⟨x,hx⟩ := hs.exists_eval_eq_zero (degree_ne_of_natDegree_ne hd0)
    have hx0 : x ≠ 0 := by
      intro he
      subst x
      exact h0 (by simpa only [←coeff_zero_eq_eval_zero] using hx)
    by_cases hxb : a*v.val x=b
    · exact ⟨x,hx,hx0,hxb⟩
    obtain ⟨g,hg⟩ := dvd_iff_isRoot.mpr hx
    have hg0 : g ≠ 0 := fun hz => hf (by rw [hg,hz,mul_zero])
    have hc0 : g.coeff 0 ≠ 0 := by
      rw [hg,mul_coeff_zero] at h0
      exact (mul_ne_zero_iff.mp h0).2
    have hgs : g.Splits := splits_X_sub_C_mul_iff.mp (hg ▸ hs)
    obtain ⟨l',r',w',H⟩ := exists_weightInterval (v := v) (a := a) (b := b) g hg0
    have Hx := weightInterval_X_sub_C (v := v) (b := b) ha hx0
    have he := h.unique (hg ▸ (Hx.mul ha H))
    have hsame : (if b<a*v.val x then 1 else 0 : ℕ) =
        if b≤a*v.val x then 1 else 0 := by split_ifs <;> omega
    have hlength : l' < r' := by omega
    have hdeg : g.natDegree < d := by
      rw [hg,natDegree_mul (X_sub_C_ne_zero _) hg0,natDegree_X_sub_C] at hd
      omega
    obtain ⟨y,hy,hy0,hyv⟩ := ih g.natDegree hdeg hgs hc0 H hlength rfl
    refine ⟨y,?_,hy0,hyv⟩
    rw [IsRoot.def,hg,eval_mul,hy, mul_zero]

/-- Transport a weighted coefficient interval through a valuation whose
restriction is a positive integral multiple of the original valuation. -/
theorem weightInterval_map_scaled {L : Type*} [Field L] (φ : K →+* L)
    (v' : DiscreteOrder L) {e : ℕ} (he : 0 < e)
    (hv : ∀ x : K, x ≠ 0 → v'.val (φ x) = (e : ℤ)*v.val x)
    {f : K[X]} {l r : ℕ} {w : ℤ}
    (h : WeightInterval v (a := a) (b := b) f l r w) :
    WeightInterval v' (a := a) (b := (e : ℤ)*b) (f.map φ) l r ((e : ℤ)*w) := by
  have hn (i : ℕ) : (f.map φ).coeff i ≠ 0 ↔ f.coeff i ≠ 0 := by simp
  have hw (i : ℕ) (hi : f.coeff i ≠ 0) :
      coefficientWeight v' (a := a) (b := (e : ℤ)*b) (f.map φ) i =
        (e : ℤ)*coefficientWeight v (a := a) (b := b) f i := by
    unfold coefficientWeight
    rw [coeff_map,hv _ hi]
    ring
  refine ⟨(hn _).mpr h.left_ne,(hn _).mpr h.right_ne,?_,?_,?_,?_⟩
  · rw [hw _ h.left_ne,h.left_eq]
  · rw [hw _ h.right_ne,h.right_eq]
  · intro i hi
    rw [hw _ ((hn _).mp hi)]
    exact mul_le_mul_of_nonneg_left (h.lower i ((hn _).mp hi)) (by positivity)
  · intro i hio hi
    rw [hw _ ((hn _).mp hi)]
    exact mul_lt_mul_of_pos_left (h.outside i hio ((hn _).mp hi)) (by positivity)

variable {p m : ℕ} {f : ℚ[X]} {l r : ℕ} {w : ℤ}

/-- A prime Newton denominator divides the ramification index of every
splitting field, including when the edge is internal. -/
theorem edge_prime_dvd_index (hp : p.Prime) (hm : 0 < m) (hmp : m < p)
    (h0 : f.coeff 0 ≠ 0)
    (h : WeightInterval (@pOrder p ⟨hp⟩) (a := p) (b := m) f l r w)
    (hlr : l < r) (K : Type*) [Field K] [NumberField K]
    (hs : (f.map (algebraMap ℚ K)).Splits)
    (P : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hP : ∀ z : ℕ, (z : 𝓞 K) ∈ P.asIdeal ↔ p ∣ z)
    (e : ℕ) (he : 0 < e) (hv : (orderOfValuation (P.valuation K)).val (p : K) = e) :
    p ∣ e := by
  let : Fact p.Prime := ⟨hp⟩
  let v := orderOfValuation (P.valuation K)
  have H := weightInterval_map_scaled (algebraMap ℚ K) v he (fun x hx => by
    change (orderOfValuation (P.valuation K)).val (x : K) = (e : ℤ)*padicValRat p x
    rw [scaled_order K P hp hP x hx,hv]) h
  have hc : (f.map (algebraMap ℚ K)).coeff 0 ≠ 0 := by simpa using h0
  obtain ⟨x,_,_,hx⟩ := exists_root_on_edge (by exact_mod_cast hp.pos) hs hc H hlr
  have hd : (p : ℤ) ∣ (e*m : ℕ) := by
    refine ⟨v.val x,?_⟩
    push_cast
    exact hx.symm
  have hd' : p ∣ e*m := by exact_mod_cast hd
  exact (hp.dvd_mul.mp hd').resolve_right (Nat.not_dvd_of_pos_of_lt hm hmp)

/-- An arbitrary prime-denominator Newton edge gives a prime divisor of
the absolute splitting-field Galois group. -/
theorem edge_prime_dvd_order (hp : p.Prime) (hm : 0 < m) (hmp : m < p)
    (h0 : f.coeff 0 ≠ 0)
    (h : WeightInterval (@pOrder p ⟨hp⟩) (a := p) (b := m) f l r w)
    (hlr : l < r) : p ∣ Nat.card f.Gal := by
  let K := f.SplittingField
  have : NumberField K := NumberField.of_module_finite ℚ K
  have : Normal ℚ K := SplittingField.instNormal f
  have : IsGalois ℚ K := isGalois_iff.mpr ⟨inferInstance,inferInstance⟩
  obtain ⟨P,hP,e,he,hd,hv⟩ := index_dvd_order K hp
  exact (edge_prime_dvd_index hp hm hmp h0 h hlr K (SplittingField.splits f)
    P hP e he hv).trans hd

/-- The same prime divisor survives extension to a number field unramified
at the chosen rational prime. -/
theorem edge_prime_dvd_relative (F : Type*) [Field F] [NumberField F]
    (hp : p.Prime) (hm : 0 < m) (hmp : m < p) (h0 : f.coeff 0 ≠ 0)
    (h : WeightInterval (@pOrder p ⟨hp⟩) (a := p) (b := m) f l r w)
    (hlr : l < r)
    (hF : ∀ P : IsDedekindDomain.HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∉ P.asIdeal ^ 2) :
    p ∣ Nat.card (f.map (algebraMap ℚ F)).Gal := by
  let g := f.map (algebraMap ℚ F)
  let K := g.SplittingField
  have : NumberField K := NumberField.of_module_finite F K
  have : Normal F K := SplittingField.instNormal g
  have : IsGalois F K := isGalois_iff.mpr ⟨inferInstance,inferInstance⟩
  obtain ⟨P,hP,e,he,hd,hv⟩ := index_dvd_relative F K hp hF
  have hs : (f.map (algebraMap ℚ K)).Splits := by
    have hs := SplittingField.splits g
    dsimp [g] at hs
    rw [Polynomial.map_map,←IsScalarTower.algebraMap_eq] at hs
    exact hs
  exact (edge_prime_dvd_index hp hm hmp h0 h hlr K hs P hP e he hv).trans hd

end TaylorGalois.Factorial
