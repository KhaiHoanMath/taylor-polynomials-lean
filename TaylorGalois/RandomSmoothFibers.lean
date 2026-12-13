import TaylorGalois.RandomDivisorCount

/-!
# Bounded fibers in the smooth-part divisor sieve

The map `(B,D',R,J) ↦ B*R*∏J` retains the rough factor `R` uniquely.
The smooth factor is `B*∏J`; its divisor count controls the choices for
`B`, and the divisor count of `B` controls the choices for `D'`.
For a finite family of residue fields the resulting multiplicity is
`T^(2r) * 2^v`, where `v` bounds the total number of sieve primes.
This is the exact algebraic fiber estimate used in BSK Lemma 9.4.
-/

noncomputable section
set_option Elab.async false
set_option maxHeartbeats 600000
namespace TaylorGalois.RandomPolynomial
open Polynomial Finset UniqueFactorizationMonoid
open scoped BigOperators Classical

variable {K : Type*} [Field K]

theorem normalizedFactors_finset_prime_prod (s : Finset K[X])
    (hs : ∀ P ∈ s, P.Monic ∧ Irreducible P) :
    normalizedFactors (∏ P ∈ s,P) = s.val := by
  change normalizedFactors (s.val.map id).prod = s.val
  rw [Multiset.map_id, normalizedFactors_prod_eq s.val (fun P hP => (hs P hP).2)]
  calc
    _ = s.val.map id := Multiset.map_congr rfl (fun P hP => (hs P hP).1.normalize_eq_self)
    _ = _ := Multiset.map_id _

theorem smooth_prime_prod {S J : Finset K[X]}
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) (hJ : J ⊆ S) :
    factorPart (fun P => P ∈ S) (∏ P ∈ J,P) = ∏ P ∈ J,P := by
  apply (factorPart_eq_self_iff _ (monic_prod_of_monic J id
    (fun P hP => (hS P (hJ hP)).1))).mpr
  intro P hP
  change P ∈ normalizedFactors (∏ Q ∈ J,Q) at hP
  rw [normalizedFactors_finset_prime_prod J (fun Q hQ => hS Q (hJ hQ))] at hP
  exact hJ hP

theorem monicDivisors_prime_prod_card_le (s : Finset K[X])
    (hs : ∀ P ∈ s, P.Monic ∧ Irreducible P) :
    (monicDivisors (∏ P ∈ s,P)).card ≤ 2^s.card := by
  have h := monicDivisors_card_le (∏ P ∈ s,P)
  simpa only [primeMultiplicity, normalizedFactors_finset_prime_prod s hs,Finset.card_val] using h

private theorem prime_prod_injective {S J J' : Finset K[X]}
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) (hJ : J ⊆ S) (hJ' : J' ⊆ S)
    (he : (∏ P ∈ J,P) = ∏ P ∈ J',P) : J = J' := by
  apply Finset.val_injective
  rw [← normalizedFactors_finset_prime_prod J (fun P hP => hS P (hJ hP)),
    ← normalizedFactors_finset_prime_prod J' (fun P hP => hS P (hJ' hP)),he]

/-- One smooth divisor and one of its monic divisors, retaining a bound
on the latter choice. -/
abbrev SmoothDivisorChoice (H : K[X]) (T : ℕ) :=
  Σ B : {B : ↥(monicDivisors H) // (monicDivisors B.val).card ≤ T},
    ↥(monicDivisors B.val.val)

private theorem card_smoothDivisorChoice_le (H : K[X]) (T : ℕ) :
    Fintype.card (SmoothDivisorChoice H T) ≤ (monicDivisors H).card*T := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _B : {B : ↥(monicDivisors H) // (monicDivisors B.val).card ≤ T}, T := by
      apply sum_le_sum
      intro B _
      simpa only [Fintype.card_coe] using B.property
    _ = Fintype.card {B : ↥(monicDivisors H) // (monicDivisors B.val).card ≤ T}*T := by simp
    _ ≤ _ := Nat.mul_le_mul_right T (by
      exact (Fintype.card_subtype_le _).trans_eq (Fintype.card_coe _))

section Tuple
variable {I A : Type*} [Fintype I] [Fintype A]
    {K : I → Type*} [∀ i, Field (K i)] [DecidableEq (∀ i, (K i)[X])]

/-- The full simultaneous smooth-sieve fiber bound. The family is indexed
without multiplicity: its four actual polynomial/subset components determine
the index. The cutoff is on the total size of the sieve subsets. -/
theorem smooth_sieve_fiber_card
    (S : ∀ i, Finset (K i)[X])
    (hS : ∀ i P, P ∈ S i → P.Monic ∧ Irreducible P)
    (B D R : A → ∀ i, (K i)[X]) (J : A → ∀ i, Finset (K i)[X])
    (hB : ∀ a i, (B a i).Monic) (hD : ∀ a i, (D a i).Monic ∧ D a i ∣ B a i)
    (hR : ∀ a i, (R a i).Monic)
    (hBS : ∀ a i, factorPart (fun P => P ∈ S i) (B a i) = B a i)
    (hRS : ∀ a i, factorPart (fun P => P ∈ S i) (R a i) = 1)
    (hJ : ∀ a i, J a i ⊆ S i)
    (T v : ℕ) (hT : ∀ a i, (monicDivisors (B a i)).card ≤ T)
    (hJv : ∀ a, ∑ i, (J a i).card ≤ v)
    (hinj : Function.Injective (fun a => (B a,D a,R a,J a)))
    (H : ∀ i, (K i)[X]) :
    ((univ : Finset A).filter (fun a =>
      (fun i => B a i*R a i*(∏ P ∈ J a i,P)) = H)).card ≤
      T^(2*Fintype.card I)*2^v := by
  let G : A → ∀ i, (K i)[X] := fun a i => ∏ P ∈ J a i,P
  let F : A → ∀ i, (K i)[X] := fun a i => B a i*R a i*G a i
  let E : Finset A := univ.filter (fun a => F a=H)
  let C : ∀ i, (K i)[X] := fun i => factorPart (fun P => P ∈ S i) (H i)
  have hG (a : A) (i : I) : (G a i).Monic :=
    monic_prod_of_monic _ _ (fun P hP => (hS i P (hJ a i hP)).1)
  have hpart (a : A) (i : I) :
      factorPart (fun P => P ∈ S i) (F a i) = B a i*G a i := by
    dsimp only [F]
    rw [factorPart_mul (fun P => P ∈ S i) ((hB a i).mul (hR a i)).ne_zero (hG a i).ne_zero,
      factorPart_mul (fun P => P ∈ S i) (hB a i).ne_zero (hR a i).ne_zero,hBS,hRS,mul_one]
    rw [show factorPart (fun P => P ∈ S i) (G a i) = G a i from
      smooth_prime_prod (hS i) (hJ a i)]
  have hE (a : A) (ha : a ∈ E) : F a = H := (mem_filter.mp ha).2
  have hC (a : A) (ha : a ∈ E) (i : I) : C i = B a i*G a i := by
    dsimp only [C]
    rw [← hE a ha]
    exact hpart a i
  rcases E.eq_empty_or_nonempty with he | ⟨a₀,ha₀⟩
  · change E.card ≤ _
    simp only [he,card_empty]
    exact Nat.zero_le _
  let e : ↥E → ∀ i, SmoothDivisorChoice (C i) T := fun a i =>
    ⟨⟨⟨B a.val i, (mem_monicDivisors_iff (factorPart_monic _ _)).mpr
      ⟨hB a.val i, by change B a.val i ∣ C i; rw [hC a.val a.property i]; exact dvd_mul_right _ _⟩⟩,
      hT a.val i⟩,
      ⟨D a.val i,(mem_monicDivisors_iff (hB a.val i)).mpr (hD a.val i)⟩⟩
  have hei : Function.Injective e := by
    intro a b hab
    have hbe (i : I) : B a.val i = B b.val i :=
      congrArg (fun x : SmoothDivisorChoice (C i) T => x.1.val.val) (congrFun hab i)
    have hde (i : I) : D a.val i = D b.val i :=
      congrArg (fun x : SmoothDivisorChoice (C i) T => x.2.val) (congrFun hab i)
    have hge (i : I) : G a.val i = G b.val i := by
      apply mul_left_cancel₀ (hB b.val i).ne_zero
      rw [← hbe i, ← hC a.val a.property i, hC b.val b.property i, hbe i]
    have hje (i : I) : J a.val i = J b.val i :=
      prime_prod_injective (hS i) (hJ a.val i) (hJ b.val i) (hge i)
    have hre (i : I) : R a.val i = R b.val i := by
      have hh := congrFun ((hE a.val a.property).trans (hE b.val b.property).symm) i
      change B a.val i*R a.val i*G a.val i = B b.val i*R b.val i*G b.val i at hh
      rw [hbe i,hge i] at hh
      exact mul_left_cancel₀ (hB b.val i).ne_zero (mul_right_cancel₀ (hG b.val i).ne_zero hh)
    apply Subtype.ext
    apply hinj
    exact Prod.ext (funext hbe) (Prod.ext (funext hde) (Prod.ext (funext hre) (funext hje)))
  have hlocal (i : I) : Fintype.card (SmoothDivisorChoice (C i) T) ≤ T^2*2^(J a₀ i).card := by
    apply (card_smoothDivisorChoice_le (C i) T).trans
    have hc : (monicDivisors (C i)).card ≤ T*2^(J a₀ i).card := by
      rw [hC a₀ ha₀ i]
      exact (monicDivisors_card_mul_le (hB a₀ i) (hG a₀ i)).trans
        (Nat.mul_le_mul (hT a₀ i) (monicDivisors_prime_prod_card_le _
          (fun P hP => hS i P (hJ a₀ i hP))))
    calc
      _ ≤ (T*2^(J a₀ i).card)*T := Nat.mul_le_mul_right T hc
      _ = _ := by ring
  change E.card ≤ _
  calc
    _ = Fintype.card ↥E := (Fintype.card_coe _).symm
    _ ≤ Fintype.card (∀ i, SmoothDivisorChoice (C i) T) := Fintype.card_le_of_injective e hei
    _ = ∏ i, Fintype.card (SmoothDivisorChoice (C i) T) := Fintype.card_pi
    _ ≤ ∏ i, T^2*2^(J a₀ i).card := prod_le_prod' (fun i _ => hlocal i)
    _ = T^(2*Fintype.card I)*2^(∑ i, (J a₀ i).card) := by
      rw [prod_mul_distrib,prod_const,card_univ,← pow_mul,prod_pow_eq_pow_sum]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (hJv a₀))

end Tuple
end TaylorGalois.RandomPolynomial
