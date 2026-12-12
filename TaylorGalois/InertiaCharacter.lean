import TaylorGalois.NewtonOrder

/-!
# The tame character on inertia

At a nonzero prime of a Dedekind domain, inertia acts by a scalar on each
successive quotient of the prime ideal filtration. The scalar on the first
quotient determines those on all other quotients. We prove faithfulness in
the tame case by applying the first nonzero term of a difference to the
finite-order relation.
-/

open NumberField IsDedekindDomain WithZero
open scoped Pointwise

namespace TaylorGalois.Inertia

variable {R G : Type*} [CommRing R] [IsDedekindDomain R] [Group G]
  [MulSemiringAction G R] {P : Ideal R} [P.IsPrime]

omit [IsDedekindDomain R] [P.IsPrime] in
theorem smul_mem_pow (σ : P.inertia G) {n : ℕ} {x : R} (hx : x ∈ P ^ n) :
    (σ : G) • x ∈ P ^ n := by
  have hs : (σ : G) • P = P := P.inertia_le_stabilizer σ.property
  have h := Ideal.smul_mem_pointwise_smul (σ : G) x (P ^ n) hx
  rwa [smul_pow', hs] at h

private theorem first_quotient (hP : P ≠ ⊥) (σ : P.inertia G)
    {π d : R} (hπ : π ∈ P ^ 1) (hπ' : π ∉ P ^ (1+1))
    (hd : (σ : G) • π - π*d ∈ P ^ (1+1)) {x : R} (hx : x ∈ P ^ 1) :
    (σ : G) • x - x*d ∈ P ^ (1+1) := by
  obtain ⟨a, b, hb, rfl⟩ := Ideal.exists_mul_add_mem_pow_succ hP π x hπ hπ' hx
  rw [show (σ : G) • (π*a+b) - (π*a+b)*d =
        ((σ : G) • π - π*d)*((σ : G) • a) + (π*d)*((σ : G) • a - a) +
        ((σ : G) • b - b*d) by rw [smul_add, smul_mul']; ring]
  refine Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_right _ _ hd) ?_)
    (Ideal.sub_mem _ (smul_mem_pow σ hb) (Ideal.mul_mem_right _ _ hb))
  rw [pow_succ]
  exact Ideal.mul_mem_mul (Ideal.mul_mem_right _ _ hπ) (σ.property a)

omit [IsDedekindDomain R] [P.IsPrime] in
private theorem all_quotients (σ : P.inertia G) (d : R)
    (hd : ∀ x ∈ P ^ 1, (σ : G) • x - x*d ∈ P ^ (1+1))
    (n : ℕ) (x : R) (hx : x ∈ P ^ n) :
    (σ : G) • x - x*d^n ∈ P ^ (n+1) := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero, mul_one, zero_add, pow_one]
    exact σ.property x
  | succ n ih =>
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on (M := P ^ n) (N := P)
      (C := fun x => (σ : G) • x - x*d^(n+1) ∈ P ^ (n+1+1)) hx ?_ ?_
    · intro a ha b hb
      have hb' : b ∈ P ^ 1 := by rwa [pow_one]
      rw [show (σ : G) • (a*b) - a*b*d^(n+1) =
          ((σ : G) • a - a*d^n)*((σ : G) • b) +
          (a*d^n)*((σ : G) • b - b*d) by rw [smul_mul', pow_succ]; ring]
      apply Ideal.add_mem
      · rw [pow_add]
        exact Ideal.mul_mem_mul (ih a ha) (smul_mem_pow σ hb')
      · rw [Nat.add_assoc, pow_add]
        exact Ideal.mul_mem_mul (Ideal.mul_mem_right _ _ ha) (hd b hb')
    · intro a b ha hb
      rw [smul_add, add_mul, add_sub_add_comm]
      exact Ideal.add_mem _ ha hb

/-- The character of inertia on the cotangent line, with the induced
action on every graded piece. -/
theorem exists_character (G : Type*) [Group G] [MulSemiringAction G R] (hP : P ≠ ⊥) :
    ∃ χ : P.inertia G →* R ⧸ P, ∀ σ : P.inertia G,
      ∃ d : R, χ σ = Ideal.Quotient.mk P d ∧
        ∀ (n : ℕ) (x : R), x ∈ P ^ n → (σ : G) • x - x*d^n ∈ P ^ (n+1) := by
  obtain ⟨π,hπ,hπ'⟩ := P.exists_mem_pow_notMem_pow_succ hP
    (Ideal.IsPrime.ne_top inferInstance) 1
  have h (σ : P.inertia G) : ∃ d : R, (σ : G) • π - π*d ∈ P ^ (1+1) := by
    obtain ⟨d,b,hb,he⟩ := Ideal.exists_mul_add_mem_pow_succ hP π _ hπ hπ' (smul_mem_pow σ hπ)
    exact ⟨d, by rwa [← he, add_sub_cancel_left]⟩
  choose d hd using h
  have hf (σ : P.inertia G) (x : R) (hx : x ∈ P ^ 1) :
      (σ : G) • x - x*d σ ∈ P ^ (1+1) :=
    first_quotient hP σ hπ hπ' (hd σ) hx
  have hu (σ : P.inertia G) (a : R) (ha : (σ : G) • π - π*a ∈ P ^ (1+1)) :
      Ideal.Quotient.mk P (d σ) = Ideal.Quotient.mk P a := by
    apply Ideal.Quotient.eq.mpr
    apply Ideal.mem_prime_of_mul_mem_pow hP hπ'
    rw [show π*(d σ - a) = ((σ : G) • π - π*a) - ((σ : G) • π - π*d σ) by ring]
    exact Ideal.sub_mem _ ha (hd σ)
  have h1 : Ideal.Quotient.mk P (d 1) = 1 := by
    rw [← map_one (Ideal.Quotient.mk P)]
    apply hu
    simp
  have hmul (σ τ : P.inertia G) :
      Ideal.Quotient.mk P (d (σ*τ)) = Ideal.Quotient.mk P (d σ) * Ideal.Quotient.mk P (d τ) := by
    rw [← map_mul]
    apply hu
    rw [Subgroup.coe_mul, mul_smul,
      show (σ : G) • ((τ : G) • π) - π*(d σ*d τ) =
          ((σ : G) • ((τ : G) • π) - ((τ : G) • π)*d σ) +
          ((τ : G) • π - π*d τ)*d σ by ring]
    exact Ideal.add_mem _ (hf σ _ (smul_mem_pow τ hπ)) (Ideal.mul_mem_right _ _ (hd τ))
  exact ⟨⟨⟨fun σ => Ideal.Quotient.mk P (d σ), h1⟩, hmul⟩,
    fun σ => ⟨d σ, rfl, all_quotients σ (d σ) (hf σ)⟩⟩

/-- The normalized order of a nonzero integral element. -/
noncomputable def depth (P : Ideal R) (a : R) : ℕ :=
  multiplicity P (Ideal.span {a})

theorem depth_spec (hP : P ≠ ⊥) {a : R} (ha : a ≠ 0) (n : ℕ) :
    a ∈ P ^ n ↔ n ≤ depth P a := by
  let V : HeightOneSpectrum R := ⟨P, inferInstance, hP⟩
  change a ∈ V.asIdeal ^ n ↔ _
  rw [← V.intValuation_le_pow_iff_mem, V.intValuation_eq_exp_neg_multiplicity ha,
    exp_le_exp, neg_le_neg_iff, Int.ofNat_le]
  rfl

theorem depth_mul (hP : P ≠ ⊥) {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) :
    depth P (a*b) = depth P a + depth P b := by
  let V : HeightOneSpectrum R := ⟨P, inferInstance, hP⟩
  have h := map_mul V.intValuation a b
  rw [V.intValuation_eq_exp_neg_multiplicity (mul_ne_zero ha hb),
    V.intValuation_eq_exp_neg_multiplicity ha, V.intValuation_eq_exp_neg_multiplicity hb,
    ← exp_add, ← neg_add, ← Nat.cast_add, exp_inj, neg_inj, Int.ofNat_inj] at h
  exact h

private theorem unipotent_trivial [Finite G] (hP : P ≠ ⊥) (hG : (Nat.card G : R) ∉ P)
    (σ : P.inertia G)
    (hσ : ∀ (n : ℕ) (a : R), a ∈ P ^ n → (σ : G) • a - a ∈ P ^ (n+1)) (x : R) :
    (σ : G) • x = x := by
  let b := (σ : G) • x - x
  by_contra h
  have hb : b ≠ 0 := sub_ne_zero.mpr h
  let m := depth P b
  have hbm : b ∈ P ^ m := (depth_spec hP hb m).mpr le_rfl
  have hbm' : b ∉ P ^ (m+1) := (depth_spec hP hb _).not.mpr (Nat.not_succ_le_self _)
  have hk (k : ℕ) : (σ : G)^k • b - b ∈ P ^ (m+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ' (σ : G), mul_smul, show (σ : G) • ((σ : G)^k • b) - b =
          (σ : G) • ((σ : G)^k • b - b) + ((σ : G) • b - b) by rw [smul_sub _ _ b]; ring]
      exact Ideal.add_mem _ (smul_mem_pow σ ih) (hσ m b hbm)
  have hx (k : ℕ) : (σ : G)^k • x - x - b*(k:R) ∈ P ^ (m+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ (σ : G), mul_smul, Nat.cast_succ, show
          (σ : G)^k • ((σ : G) • x) - x - b*((k:R)+1) =
            ((σ : G)^k • b - b) + ((σ : G)^k • x - x - b*(k:R)) by
              dsimp [b]; rw [smul_sub]; ring]
      exact Ideal.add_mem _ (hk k) ih
  have hx' := hx (Nat.card G)
  rw [pow_card_eq_one', one_smul, sub_self, zero_sub] at hx'
  exact hG (Ideal.mem_prime_of_mul_mem_pow hP hbm' (neg_mem_iff.mp hx'))

/-- If the group order is a unit at the prime, the character is faithful. -/
theorem exists_tame_character [Finite G] [FaithfulSMul G R] (hP : P ≠ ⊥)
    (hG : (Nat.card G : R) ∉ P) :
    ∃ χ : P.inertia G →* R ⧸ P, Function.Injective χ ∧ ∀ σ : P.inertia G,
      ∃ d : R, χ σ = Ideal.Quotient.mk P d ∧
        ∀ (n : ℕ) (x : R), x ∈ P ^ n → (σ : G) • x - x*d^n ∈ P ^ (n+1) := by
  obtain ⟨χ,hχ⟩ := exists_character G hP
  refine ⟨χ, (injective_iff_map_eq_one χ).mpr ?_, hχ⟩
  intro σ hσ
  apply Subtype.ext
  apply FaithfulSMul.eq_of_smul_eq_smul (α := R)
  intro x
  rw [Subgroup.coe_one, one_smul]
  apply unipotent_trivial hP hG σ _ x
  obtain ⟨d,hd,hq⟩ := hχ σ
  intro n a ha
  have he : d^n - 1 ∈ P := Ideal.Quotient.eq.mp (by rw [map_pow, ← hd, hσ, one_pow, map_one])
  rw [show (σ : G) • a - a = ((σ : G) • a - a*d^n) + a*(d^n - 1) by ring]
  exact Ideal.add_mem _ (hq n a ha) (by rw [pow_succ]; exact Ideal.mul_mem_mul ha he)

theorem isCyclic_inertia [Finite G] [FaithfulSMul G R] (hP : P ≠ ⊥)
    (hG : (Nat.card G : R) ∉ P) : IsCyclic (P.inertia G) := by
  obtain ⟨χ, hinj, -⟩ := exists_tame_character hP hG
  exact isCyclic_of_injective_ringHom χ hinj

end TaylorGalois.Inertia
