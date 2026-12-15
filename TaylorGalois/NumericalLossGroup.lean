import TaylorGalois.NumericalLossBlocks
import TaylorGalois.NumericalLossSieve
import TaylorGalois.NumericalLossShortCycle
import TaylorGalois.NumericalLossWitness
import TaylorGalois.SliceProfile
import TaylorGalois.InertiaDouble
import TaylorGalois.ReciprocalWeights

/-!
# The exact numerical-loss Galois bridge with one explicit supply input

The block and short-cycle losses, actual Newton indices, irreducibility,
and number-field transfer are proved at the manuscript's original cutoff.
The sole prime-distribution lower input is the displayed count of the
wide packet. This module does not prove that lower bound or treat it as
an axiom. In particular, the theorem name retains this dependency.
-/

noncomputable section
namespace TaylorGalois.Primes.NumericalLoss
open Finset Polynomial Reciprocal Central
open scoped Classical

/-- The original numerical prime-loss group conclusions follow from the
explicit full-packet lower bound. All upper losses and all Galois steps
are supplied by checked proofs at the exact stated threshold. -/
theorem group_at_threshold_of_packet_lower_bound
    (F : Type*) [Field F] [NumberField F]
    {a : ℤ} {b c n r : ℕ} {C : ℝ} {u : ℕ → ℚ}
    (h : Slice.Profile a b c (PrimeSupply.modulus b) r)
    (hC : 0 ≤ C) (hn : PrimeSupply.threshold F a b C ≤ n)
    (S E : Finset ℕ)
    (hprime : ∀ p ∈ S, p.Prime)
    (hlower : ∀ p ∈ S, 6*((b : ℝ)/(8*c))*n < (p : ℝ))
    (hupper : ∀ p ∈ S, (p : ℝ) ≤ 7*((b : ℝ)/(8*c))*n)
    (hmod : ∀ p ∈ S, p ≡ r [MOD PrimeSupply.modulus b])
    (hE : (E.card : ℝ) ≤ (1/100)*(((b : ℝ)/(8*c))*n /
      ((Nat.totient (PrimeSupply.modulus b) : ℝ)*Real.log n)))
    (hsupply : (4/5)*(((b : ℝ)/(8*c))*n /
      ((Nat.totient (PrimeSupply.modulus b) : ℝ)*Real.log n)) < (S.card : ℝ))
    (hu : ∀ i ≤ n, u i ≠ 0)
    (hgood : ∀ p ∈ S, p ∉ E → ∀ j : ℕ,
      a+b*(j : ℤ)=(c : ℤ)*p → GoodWeights n p j u) :
    let f := (row a b n u).map (Rat.castHom F);
      Irreducible f ∧ alt f ≤ image f ∧ (Odd n → image f = ⊤) := by
  let Q := PrimeSupply.modulus b
  let kappa : ℝ := (b : ℝ)/(8*c)
  let T : ℝ := kappa*n/((Q.totient : ℝ)*Real.log n)
  obtain ⟨hnexp, hQlog⟩ := threshold_log_bounds F hn
  have hn0 : (0 : ℝ) < n := (Real.exp_pos 60).trans_le hnexp
  have ht : 60 ≤ Real.log n := (Real.le_log_iff_exp_le hn0).mpr hnexp
  have ht0 : 0 < Real.log n := by linarith
  have hcR : (0 : ℝ) < c := by exact_mod_cast h.num
  have hk : (1/8 : ℝ) ≤ kappa := by
    dsimp [kappa]
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 8*c)).mpr
    have hbR : (2 : ℝ) ≤ b := by exact_mod_cast h.large
    have hcR2 : (c : ℝ) ≤ 2 := by exact_mod_cast h.small
    nlinarith
  have hk0 : 0 < kappa := by linarith
  have hphi : (0 : ℝ) < Q.totient := by exact_mod_cast Nat.totient_pos.mpr h.pos
  have hT : 0 < T := by dsimp [T]; positivity
  obtain ⟨hbound, hF⟩ := PrimeSupply.threshold_spec F h.large hC hn
  have hn40 : 40 ≤ n := by unfold PrimeSupply.bound at hbound; omega
  choose! j w heq hcop hj2 hjtop hjlow hjup hpC using
    (fun p (hp : p ∈ S) => wide_index F h hC hn
      (hprime p hp) (hmod p hp) (hlower p hp) (hupper p hp))
  let W := S.filter fun p => p ∉ E ∧ (49/8)*kappa*n < (p : ℝ) ∧ ¬ (n-j p) ∣ n
  have hs : (1/10)*T < (W.card : ℝ) :=
    short_survivor_card S E j hnexp h.pos h.num hQlog hk hprime hlower hmod
      heq hjup hE hsupply
  have hphilog : (Q.totient : ℝ) ≤ 5*Real.log n :=
    (by exact_mod_cast Nat.totient_le Q : (Q.totient : ℝ) ≤ Q).trans hQlog
  have hlargeT := sqrt_card_budget hnexp hphi hphilog hk
  have hscale : (1 : ℝ) < (1/10)*T := by
    change Real.sqrt n+1 < (1/100)*T at hlargeT
    linarith [Real.sqrt_nonneg (n : ℝ)]
  have hcard : 1 < W.card := by exact_mod_cast hscale.trans hs
  obtain ⟨p, hp, p', hp', hne⟩ := one_lt_card.mp hcard
  obtain ⟨hpS, hpE, hpshort, hpdiv⟩ := mem_filter.mp hp
  obtain ⟨hpS', hpE', _, _⟩ := mem_filter.mp hp'
  have hjne : j p ≠ j p' := by
    intro he
    have hlin : (c : ℤ)*p=(c : ℤ)*p' := by
      rw [← heq p hpS, ← heq p' hpS', he]
    exact hne (Int.natCast_inj.mp (mul_left_cancel₀
      (by exact_mod_cast h.num.ne' : (c : ℤ) ≠ 0) hlin))
  have hsum : j p+j p' ≠ n := by
    have h1 := hjlow p hpS
    have h2 := hjlow p' hpS'
    omega
  have good (z : ℕ) (hz : z ∈ S) (he : z ∉ E) : GoodWeights n z (j z) u :=
    hgood z hz he (j z) (heq z hz)
  have hi := weighted_irreducible F (w p hpS) (w p' hpS') hjne hsum
    hF hu (good p hpS hpE) (good p' hpS' hpE')
  have htests : Inertia.Tests (fun i => ∃ z ∈ S, z ∉ E ∧ i=j z) n := by
    constructor
    · exact ⟨j p, short_index F h hn (heq p hpS) hpshort,
        hjtop p hpS, hpdiv, p, hpS, hpE, rfl⟩
    · intro m l hm hml hfactor
      have hblocks := block_survivor_card S E j hnexp h.pos
        (Nat.dvd_lcm_right _ _) h.num h.div hQlog hk hm hml hfactor.symm
        hprime hlower hupper hmod
        (fun z hz => ⟨(w z hz).le, heq z hz, hcop z hz⟩) hE hsupply
      let V := S.filter fun z => z ∉ E ∧ ¬ m ∣ j z ∧ ¬ l ∣ j z
      have hV : (0 : ℝ) < V.card :=
        (by positivity : (0 : ℝ) < (1/10)*T).trans hblocks
      obtain ⟨z, hz⟩ := card_pos.mp (by exact_mod_cast hV : 0 < V.card)
      obtain ⟨hzS, hzE, hzm, hzl⟩ := mem_filter.mp hz
      exact ⟨j z, hj2 z hzS, hjtop z hzS, hzm, hzl, z, hzS, hzE, rfl⟩
  have hd : ((row a b n u).map (Rat.castHom F)).natDegree=n := by
    rw [natDegree_map, (w p hpS).degree hu]
  refine ⟨hi, Inertia.Types.large_image ?_ hi hd hn40⟩
  apply htests.mono
  rintro i ⟨z, hzS, hzE, rfl⟩
  have wz := w z hzS
  let : Fact z.Prime := ⟨wz.prime⟩
  simpa only [wz.degree hu] using
    Inertia.twoEdge_cycles (wz.twoEdge_weights hu (good z hzS hzE))
      (by rw [wz.degree hu]; exact wz.large) (hF z wz.prime wz.large) rfl

end TaylorGalois.Primes.NumericalLoss
