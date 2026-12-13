import TaylorGalois.TailPrimePowerOrbits
import TaylorGalois.TailDiscriminantLocalSum

/-!
# The long root-field prime for a prime-power final coefficient

The root has norm of absolute value `p^e`, so it lies in a prime above
`p`. The slope denominator divides that prime's ramification index.
When the slope length exceeds half the field degree, the degree budget
forces exact ramification index `m` and residue degree one.
-/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace TaylorGalois.Tail
open NumberField Polynomial Finset IsDedekindDomain Reciprocal
open scoped Classical

variable {K : Type*} [Field K] [NumberField K]

theorem positive_prime_power_root_prime_data (pb : PowerBasis ℚ K)
    (hi : IsIntegral ℤ pb.gen) {N k n p e : ℕ} (hp : p.Prime)
    (he : 0 < e) (hM : N+1=p^e) (hk : 0 < k) (hn : k ≤ n)
    (hc : (n+1-k).Coprime e) (hlong : n < 2*(n+1-k))
    (hmin : minpoly ℚ pb.gen = (positive N k n).reverse) :
    ∃ P : Ideal (𝓞 K), P.IsPrime ∧ (p : 𝓞 K) ∈ P ∧
      P.ramificationIdx ℤ = n+1-k ∧ P.inertiaDeg ℤ = 1 := by
  let q := (positive N k n).reverse
  let f := (integral N k n).reverse
  have hq0 : q.coeff 0 = N+1 := by
    have h := congrArg (fun r : ℚ[X] => r.eval 0) (reverse_positive_identity N hn)
    have hmpos : n+1-k ≠ 0 := by omega
    simp [threeTerm,hmpos] at h
    rw [← coeff_zero_eq_eval_zero] at h
    dsimp [q]
    linarith
  have hNorm : |Algebra.norm ℚ pb.gen| = (N+1 : ℕ) := by
    rw [Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, hmin, hq0, abs_mul,
      abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [abs_of_nonneg (by positivity)]
    push_cast
    rfl
  let α : 𝓞 K := ⟨pb.gen,hi⟩
  let I : Ideal (𝓞 K) := Ideal.span {α}
  have hNI : I.absNorm = p^e := by
    rw [show I = Ideal.span {α} from rfl,Ideal.absNorm_span_singleton]
    have hh : (((Algebra.norm ℤ) α).natAbs : ℚ) = (N+1 : ℕ) := by
      rw [Nat.cast_natAbs,Int.cast_abs,Algebra.coe_norm_int]
      exact hNorm
    exact hM ▸ (by exact_mod_cast hh : ((Algebra.norm ℤ) α).natAbs = N+1)
  have hpow : 1 < p^e := one_lt_pow₀ hp.one_lt he.ne'
  have hI : I ≠ ⊤ := by
    intro hh
    rw [hh,Ideal.absNorm_top] at hNI
    omega
  obtain ⟨P,hP,hIP⟩ := Ideal.exists_le_maximal I hI
  let : P.IsMaximal := hP
  have hα : α ∈ P := hIP (Ideal.subset_span (Set.mem_singleton α))
  have hα0 : α ≠ 0 := by
    intro hh
    rw [show I = Ideal.span {α} from rfl,hh,Ideal.span_singleton_zero,Ideal.absNorm_bot] at hNI
    omega
  have hP0 : P ≠ ⊥ := by intro hh; exact hα0 (Ideal.mem_bot.mp (hh ▸ hα))
  let P' : HeightOneSpectrum (𝓞 K) := ⟨P,hP.isPrime,hP0⟩
  have hroot : (f.map (algebraMap ℤ K)).IsRoot (α : K) := by
    rw [IsRoot.def,←eval₂_eq_eval_map,IsScalarTower.algebraMap_eq ℤ ℚ K,←eval₂_map]
    change aeval pb.gen (ThreeTerm.overQ f) = 0
    rw [show ThreeTerm.overQ f = (positive N k n).reverse from integral_reverse_map N k n,
      ←hmin]
    exact minpoly.aeval ℚ pb.gen
  have hrel := positive_integral_root_relation hn α hroot
  have hMp : (N+1 : 𝓞 K) ∈ P := by
    rw [←hrel]
    exact P.mul_mem_right _ (P.pow_mem_of_mem hα (n+1-k) (by omega))
  have hpP : (p : 𝓞 K) ∈ P := by
    apply hP.isPrime.mem_of_pow_mem e
    simpa only [←Nat.cast_pow,←hM,Nat.cast_add_one] using hMp
  have hv := positive_prime_power_root_order hp he hM hk hn α hroot P' hpP hα
  rw [order_p_eq_ramification hp P' hpP] at hv
  have hd : n+1-k ∣ P.ramificationIdx ℤ := by
    apply hc.dvd_of_dvd_mul_left
    have hh : (n+1-k : ℕ) ∣ e*P.ramificationIdx ℤ := by
      have hz : ((n+1-k : ℕ) : ℤ) ∣ (e : ℤ)*(P.ramificationIdx ℤ : ℤ) := ⟨_,hv.symm⟩
      exact_mod_cast hz
    exact hh
  let T := IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 K)
  have hqbot : (Ideal.span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ := by
    simpa using (Int.natCast_ne_zero.mpr hp.ne_zero)
  let : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsPrime :=
    (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hp)
  let : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsMaximal :=
    (inferInstance : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsPrime).isMaximal hqbot
  have hPT : P ∈ T := (IsDedekindDomain.mem_primesOverFinset_iff hqbot (𝓞 K)).mpr
    ⟨hP.isPrime,⟨(Places.over_span hp P hpP).symm⟩⟩
  have hdegree : Module.finrank ℚ K=n := by
    rw [pb.finrank,←pb.natDegree_minpoly,hmin,reverse_positive_degree N hk hn]
  have hb : P.ramificationIdx ℤ*P.inertiaDeg ℤ ≤ n := by
    have hh := Finset.single_le_sum
      (fun Q (_ : Q ∈ T) => Nat.zero_le (Q.ramificationIdx ℤ*Q.inertiaDeg ℤ)) hPT
    rw [ramification_inertia_finset_sum hp,hdegree] at hh
    exact hh
  have hfpos := P.inertiaDeg_pos ℤ
  have hepos := P.ramificationIdx_pos ℤ
  have hml : n+1-k ≤ P.ramificationIdx ℤ := Nat.le_of_dvd hepos hd
  have hfle : P.inertiaDeg ℤ ≤ 1 := by nlinarith
  have hf : P.inertiaDeg ℤ = 1 := by omega
  have hep : P.ramificationIdx ℤ = n+1-k := by
    rw [hf,mul_one] at hb
    obtain ⟨a,ha⟩ := hd
    have ha0 : 0 < a := by nlinarith
    have ha1 : a ≤ 1 := by nlinarith
    have haeq : a=1 := by omega
    simpa only [haeq,mul_one] using ha
  exact ⟨P,hP.isPrime,hpP,hep,hf⟩

end TaylorGalois.Tail
