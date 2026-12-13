import TaylorGalois.InertiaCharacter
import TaylorGalois.PermutationBlocks
import Mathlib.GroupTheory.PGroup
import Mathlib.Algebra.CharP.Reduced

/-!
# The wild kernel of the inertia character

For a faithful finite action on a Dedekind domain, the kernel of the
character on the cotangent line is a group of prime-power order in the
residue characteristic.  The quotient is cyclic and has order coprime
to that characteristic.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.Inertia
open NumberField IsDedekindDomain

variable {R G : Type*} [CommRing R] [IsDedekindDomain R] [Group G]
  [MulSemiringAction G R] [FaithfulSMul G R] {P : Ideal R} [P.IsPrime]

/-- An automorphism acting trivially on every graded piece cannot have
nontrivial finite order invertible in the residue field. -/
theorem unipotent_eq_one_of_pow_eq_one (hP : P ≠ ⊥) (σ : P.inertia G)
    {t : ℕ} (ht : (σ : G)^t = 1) (hunit : (t : R) ∉ P)
    (hσ : ∀ (n : ℕ) (a : R), a ∈ P^n → (σ : G) • a-a ∈ P^(n+1)) :
    σ = 1 := by
  apply Subtype.ext
  apply FaithfulSMul.eq_of_smul_eq_smul (α := R)
  intro x
  rw [Subgroup.coe_one, one_smul]
  let b := (σ : G) • x-x
  by_contra h
  have hb : b ≠ 0 := sub_ne_zero.mpr h
  let m := depth P b
  have hbm : b ∈ P^m := (depth_spec hP hb m).mpr le_rfl
  have hbm' : b ∉ P^(m+1) := (depth_spec hP hb _).not.mpr (Nat.not_succ_le_self _)
  have hk (k : ℕ) : (σ : G)^k • b-b ∈ P^(m+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ' (σ : G), mul_smul, show (σ : G) • ((σ : G)^k • b)-b =
        (σ : G) • ((σ : G)^k • b-b) + ((σ : G) • b-b) by rw [smul_sub _ _ b]; ring]
      exact Ideal.add_mem _ (smul_mem_pow σ ih) (hσ m b hbm)
  have hx (k : ℕ) : (σ : G)^k • x-x-b*(k:R) ∈ P^(m+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ (σ : G), mul_smul, Nat.cast_succ,
        show (σ : G)^k • ((σ : G) • x)-x-b*((k:R)+1) =
          ((σ : G)^k • b-b) + ((σ : G)^k • x-x-b*(k:R)) by
            dsimp [b]; rw [smul_sub]; ring]
      exact Ideal.add_mem _ (hk k) ih
  have hx' := hx t
  rw [ht, one_smul, sub_self, zero_sub] at hx'
  exact hunit (Ideal.mem_prime_of_mul_mem_pow hP hbm' (neg_mem_iff.mp hx'))

theorem kernel_character_isPGroup [Finite G] {p : ℕ} (hp : p.Prime)
    [CharP (R ⧸ P) p] (hP : P ≠ ⊥) (χ : P.inertia G →* R ⧸ P)
    (hχ : ∀ σ : P.inertia G, ∃ d : R, χ σ = Ideal.Quotient.mk P d ∧
      ∀ (n : ℕ) (a : R), a ∈ P^n → (σ : G) • a-a*d^n ∈ P^(n+1)) :
    IsPGroup p χ.ker := by
  apply IsPGroup.of_card_dvd_pow (n := Nat.card χ.ker)
  apply (Nat.dvd_pow_self_iff (show Nat.card χ.ker ≠ 0 from Nat.card_pos.ne') hp.ne_zero).mpr
  intro q hq
  obtain ⟨hqp, hqdvd, _⟩ := Nat.mem_primeFactors.mp hq
  have hqp' : q = p := by
    by_contra hne
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' q (hp := ⟨hqp⟩) hqdvd
    have hqP : (q : R) ∉ P := by
      intro hh
      have hz : (q : R ⧸ P) = 0 := by
        rw [← map_natCast (Ideal.Quotient.mk P) q, Ideal.Quotient.eq_zero_iff_mem]
        exact hh
      have hd := (CharP.cast_eq_zero_iff (R ⧸ P) p q).mp hz
      exact hne ((Nat.prime_dvd_prime_iff_eq hp hqp).mp hd).symm
    have hpow : g^q = 1 := by simpa only [hg] using pow_orderOf_eq_one g
    have hpow' : ((g : P.inertia G) : G)^q = 1 := by
      simpa only [Subgroup.coe_pow, Subgroup.coe_one] using
        congrArg (fun a : χ.ker => ((a : P.inertia G) : G)) hpow
    have he : (g : P.inertia G) = 1 := by
      apply unipotent_eq_one_of_pow_eq_one hP (g : P.inertia G) hpow' hqP
      obtain ⟨d, hd, hgraded⟩ := hχ g
      intro n a ha
      have hd' : d^n-1 ∈ P := Ideal.Quotient.eq.mp (by
        rw [map_pow, ← hd, show χ (g : P.inertia G) = 1 from g.property,
          one_pow, map_one])
      rw [show ((g : P.inertia G) : G) • a-a =
        (((g : P.inertia G) : G) • a-a*d^n) + a*(d^n-1) by ring]
      exact Ideal.add_mem _ (hgraded n a ha)
        (by rw [pow_succ]; exact Ideal.mul_mem_mul ha hd')
    have hg1 : g = 1 := Subtype.ext he
    have : q = 1 := by simpa only [hg1, orderOf_one] using hg.symm
    exact hqp.ne_one this
  exact Nat.mem_primeFactors.mpr ⟨hqp, hqp' ▸ dvd_rfl, hp.ne_zero⟩

omit [IsDedekindDomain R] [FaithfulSMul G R] in
theorem character_quotient_cyclic [Finite G] (χ : P.inertia G →* R ⧸ P) :
    IsCyclic ((P.inertia G) ⧸ χ.ker) := by
  let ψ : (P.inertia G) ⧸ χ.ker →* R ⧸ P := QuotientGroup.lift χ.ker χ le_rfl
  apply isCyclic_of_injective_ringHom ψ
  apply (injective_iff_map_eq_one ψ).mpr
  intro x
  refine Quotient.inductionOn' x ?_
  intro a ha
  exact (QuotientGroup.eq_one_iff a).mpr ha

omit [IsDedekindDomain R] [FaithfulSMul G R] in
theorem character_quotient_coprime [Finite G] {p : ℕ} (hp : p.Prime)
    [CharP (R ⧸ P) p] (χ : P.inertia G →* R ⧸ P) :
    p.Coprime (Nat.card ((P.inertia G) ⧸ χ.ker)) := by
  let : Fact p.Prime := ⟨hp⟩
  rw [hp.coprime_iff_not_dvd]
  intro hd
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p (hp := ⟨hp⟩) hd
  let ψ : (P.inertia G) ⧸ χ.ker →* R ⧸ P := QuotientGroup.lift χ.ker χ le_rfl
  have hinj : Function.Injective ψ := by
    apply (injective_iff_map_eq_one ψ).mpr
    intro x
    refine Quotient.inductionOn' x ?_
    intro a ha
    exact (QuotientGroup.eq_one_iff a).mpr ha
  have hgpow : g^p = 1 := by simpa only [hg] using pow_orderOf_eq_one g
  have hψ : ψ g = 1 := by
    apply (frobenius_inj (R ⧸ P) p)
    change (ψ g)^p = 1^p
    rw [← map_pow, hgpow, map_one, one_pow]
  have he : g = 1 := hinj (by simpa using hψ)
  have : p = 1 := by simpa only [he, orderOf_one] using hg.symm
  exact hp.ne_one this

theorem exists_wild_character [Finite G] {p : ℕ} (hp : p.Prime)
    [CharP (R ⧸ P) p] (hP : P ≠ ⊥) :
    ∃ χ : P.inertia G →* R ⧸ P, IsPGroup p χ.ker ∧
      IsCyclic ((P.inertia G) ⧸ χ.ker) ∧
      p.Coprime (Nat.card ((P.inertia G) ⧸ χ.ker)) := by
  obtain ⟨χ, hχ⟩ := exists_character G hP
  exact ⟨χ, kernel_character_isPGroup hp hP χ hχ,
    character_quotient_cyclic χ, character_quotient_coprime hp χ⟩

end TaylorGalois.Inertia

namespace TaylorGalois
open MulAction

/-- A normal p-subgroup fixes every point whose ambient orbit has size
coprime to p.  This is the finite-action form of the assertion that wild
inertia fixes a tame orbit. -/
theorem normal_pGroup_fixes_of_orbit_coprime
    {G α : Type*} [Group G] [MulAction G α] [Finite α]
    {p : ℕ} (hp : p.Prime) (H : Subgroup G) [H.Normal]
    (hH : IsPGroup p H) (x : α) (hc : p.Coprime (orbit G x).ncard) :
    ∀ σ : H, σ • x = x := by
  classical
  let : Fintype α := Fintype.ofFinite α
  let : Fact p.Prime := ⟨hp⟩
  have hB : IsBlock G (orbit H x) := IsBlock.orbit_of_normal x
  have hsub : orbit H x ⊆ orbit G x := by
    rintro y ⟨σ, rfl⟩
    exact ⟨(σ : G), rfl⟩
  have hd : (orbit H x).ncard ∣ (orbit G x).ncard :=
    ⟨_, (block_mul_orbit_card hB (mem_orbit_self x) hsub).symm⟩
  obtain ⟨a, ha⟩ := hH.card_orbit x
  have hone : (orbit H x).ncard = 1 := by
    change Nat.card (orbit H x) = 1
    rw [ha]
    by_cases hz : a = 0
    · simp [hz]
    · have hdiv : p ∣ (orbit H x).ncard := by
        change p ∣ Nat.card (orbit H x)
        rw [ha]
        exact dvd_pow_self p hz
      exact False.elim ((hp.coprime_iff_not_dvd.mp hc) (hdiv.trans hd))
  apply (mem_fixedPoints_iff_card_orbit_eq_one (M := H) (a := x)).mpr
  change Nat.card (orbit H x) = 1 at hone
  simpa only [Nat.card_eq_fintype_card] using hone

end TaylorGalois
