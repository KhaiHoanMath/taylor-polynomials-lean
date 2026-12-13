import TaylorGalois.Primes
import Mathlib.Data.ZMod.Units
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Tactic.IntervalCases

/-!
# Lower halves of reduced residue systems

The arithmetic step in Corollary 4.10. For a modulus at least three,
the lower half of the reduced residues generates the whole unit group
except at seven moduli. The hard case is the modulus 2b with b even.
We use two primes between b/ℓ and 2b/ℓ for ℓ the least prime missing
from b. At most one can divide b.
-/

namespace TaylorGalois.HalfUnits

/-- The exceptional moduli (the denominator 3 gives two possible moduli). -/
def Exceptional (q : ℕ) : Prop :=
  q = 3 ∨ q = 4 ∨ q = 6 ∨ q = 8 ∨ q = 12 ∨ q = 20 ∨ q = 24

/-- Representatives in (0,q/2) in the unit group. -/
def lower (q : ℕ) : Set (ZMod q)ˣ :=
  {u | 2 * (u : ZMod q).val < q}

private def Crossing (q : ℕ) : Prop :=
  ∃ i j : ℕ, i.Coprime q ∧ j.Coprime q ∧ 2*i < q ∧ 2*j < q ∧ q < 2*((i*j)%q)

private theorem two_primes {n : ℕ} (hn : 6 ≤ n) :
    ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ n < p ∧ p < r ∧ r < 2*n := by
  by_cases h24 : 24 ≤ n
  · obtain ⟨p,r,s,hp,hr,_,h₁,h₂,h₃,h₄⟩ := Primes.three h24
    exact ⟨p,r,hp,hr,by omega,h₂,by omega⟩
  by_cases h19 : 19 ≤ n
  · exact ⟨29,31,by norm_num,by norm_num,by omega,by decide,by omega⟩
  by_cases h17 : 17 ≤ n
  · exact ⟨19,23,by norm_num,by norm_num,by omega,by decide,by omega⟩
  by_cases h13 : 13 ≤ n
  · exact ⟨17,19,by norm_num,by norm_num,by omega,by decide,by omega⟩
  by_cases h11 : 11 ≤ n
  · exact ⟨13,17,by norm_num,by norm_num,by omega,by decide,by omega⟩
  by_cases h7 : 7 ≤ n
  · exact ⟨11,13,by norm_num,by norm_num,by omega,by decide,by omega⟩
  exact ⟨7,11,by norm_num,by norm_num,by omega,by decide,by omega⟩

/-- An elementary lower bound for any multiple of the primorial below k. -/
private theorem primorial_lower {k n : ℕ} (hk : 11 ≤ k) (hn : 0 < n)
    (hd : ∀ p : ℕ, p.Prime → p < k → p ∣ n) : k*k ≤ n := by
  induction k using Nat.strong_induction_on generalizing n with
  | h k ih =>
    by_cases h22 : 22 ≤ k
    · obtain ⟨p,hp,pl,pu⟩ := Nat.bertrand ((k-1)/2) (by omega)
      have pk : p < k := by omega
      obtain ⟨z,rfl⟩ := hd p hp pk
      have hz : 0 < z := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hn
      have aux : p*p ≤ z := by
        refine ih p pk (by omega) hz ?_
        intro r hr hrp
        exact (hr.dvd_mul.mp (hd r hr (hrp.trans pk))).resolve_left fun h =>
          hrp.ne ((Nat.prime_dvd_prime_iff_eq hr hp).mp h)
      calc
        k*k ≤ (2*p)*(2*p) := Nat.mul_le_mul (by omega) (by omega)
        _ = 4*(p*p) := by ring
        _ ≤ p*z := Nat.mul_le_mul (by omega) aux
    have h6 : 6 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide : Nat.Coprime 2 3) (hd 2 (by decide) (by omega)) (hd 3 (by decide) (by omega))
    have h30 : 30 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide : Nat.Coprime 6 5) h6 (hd 5 (by decide) (by omega))
    have h210 : 210 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide : Nat.Coprime 30 7) h30 (hd 7 (by decide) (by omega))
    by_cases h : k ≤ 14
    · exact (Nat.mul_le_mul h h).trans ((by decide : 14*14 ≤ 210).trans (Nat.le_of_dvd hn h210))
    have h2310 : 2310 ∣ n := Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide : Nat.Coprime 210 11) h210 (hd 11 (by decide) (by omega))
    have h21 : k ≤ 21 := by omega
    exact (Nat.mul_le_mul h21 h21).trans
      ((by decide : 21*21 ≤ 2310).trans (Nat.le_of_dvd hn h2310))

private theorem missing_prime {b : ℕ} (hb : 50 ≤ b) (he : 2 ∣ b) :
    ∃ p : ℕ, 3 ≤ p ∧ p.Coprime (2*b) ∧ p*p ≤ b := by
  have ex : ∃ p : ℕ, p.Prime ∧ ¬p ∣ b := by
    obtain ⟨p,h,hp⟩ := Nat.exists_infinite_primes (b+1)
    exact ⟨p,hp,Nat.not_dvd_of_pos_of_lt (by omega) h⟩
  let p := Nat.find ex
  obtain ⟨hp,hn⟩ := (show p.Prime ∧ ¬p ∣ b from Nat.find_spec ex)
  have hp3 : 3 ≤ p := by
    have h2 := hp.two_le
    have hp2 : p ≠ 2 := fun h => hn (h.symm ▸ he)
    omega
  refine ⟨p,hp3,?_,?_⟩
  · exact hp.coprime_iff_not_dvd.mpr fun h => (hp.dvd_mul.mp h).elim
      (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega)) hn
  by_cases h11 : 11 ≤ p
  · apply primorial_lower h11 (by omega)
    intro r hr hrp
    by_contra h
    exact Nat.find_min ex hrp ⟨hr,h⟩
  have h7 : p ≤ 7 := by
    by_contra! h
    interval_cases p <;> norm_num at hp
  exact (Nat.mul_le_mul h7 h7).trans (by omega)

private theorem crossing_large {b : ℕ} (hb : 50 ≤ b) (he : 2 ∣ b) :
    Crossing (2*b) := by
  obtain ⟨p,h3,hcp,hp⟩ := missing_prime hb he
  have hp0 : 0 < p := by omega
  have hn : 6 ≤ b / p := by
    rw [Nat.le_div_iff_mul_le hp0]
    by_cases h : 6 ≤ p
    · exact (Nat.mul_le_mul_right p h).trans hp
    · omega
  obtain ⟨r,s,hr,hs,hrl,hrs,hsu⟩ := two_primes hn
  have hpr : b < p*r := by
    rw [mul_comm, ← Nat.div_lt_iff_lt_mul hp0]
    exact hrl
  have hps : p*s < 2*b := by
    calc
      p*s < p*(2*(b/p)) := Nat.mul_lt_mul_of_pos_left hsu hp0
      _ = 2*(p*(b/p)) := by ring
      _ ≤ 2*b := Nat.mul_le_mul_left 2 (Nat.mul_div_le b p)
  have hnr : p < r := ((Nat.le_div_iff_mul_le hp0).mpr hp).trans_lt hrl
  have good : ∃ v : ℕ, v.Prime ∧ r ≤ v ∧ v ≤ s ∧ ¬v ∣ b := by
    by_cases hd : r ∣ b
    · refine ⟨s,hs,hrs.le,le_rfl,?_⟩
      intro hd'
      have hm : r*s ∣ b := ((Nat.coprime_primes hr hs).mpr hrs.ne).mul_dvd_of_dvd_of_dvd hd hd'
      have hlt : p*r ≤ r*s := by rw [mul_comm]; exact Nat.mul_le_mul_left _ (hnr.trans hrs).le
      exact hpr.not_ge (hlt.trans (Nat.le_of_dvd (by omega) hm))
    · exact ⟨r,hr,le_rfl,hrs.le,hd⟩
  obtain ⟨v,hv,hl,hu,hnd⟩ := good
  have hvp : p < v := hnr.trans_le hl
  have hvu : p*v < 2*b := (Nat.mul_le_mul_left p hu).trans_lt hps
  have hvl : b < p*v := hpr.trans_le (Nat.mul_le_mul_left p hl)
  have hvb : v < b := by
    have h : 3*v ≤ p*v := Nat.mul_le_mul_right _ h3
    omega
  refine ⟨p,v,hcp,?_,by omega,by omega,?_⟩
  · exact hv.coprime_iff_not_dvd.mpr fun h => (hv.dvd_mul.mp h).elim
      (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) (by omega)) hnd
  · rw [Nat.mod_eq_of_lt hvu]; omega

private theorem crossing_small {b : ℕ} (hb : 2 ≤ b) (h : b < 50)
    (he : 2 ∣ b) (hne : ¬Exceptional (2*b)) : Crossing (2*b) := by
  unfold Exceptional at hne
  obtain ⟨k,rfl⟩ := he
  have hk : 4 ≤ k := by omega
  have hk' : k ≤ 24 := by omega
  -- A single product in the upper half suffices for each remaining modulus.
  interval_cases k <;> first
    | omega
    | exact ⟨3,3,by decide⟩
    | exact ⟨3,5,by decide⟩
    | exact ⟨3,7,by decide⟩
    | exact ⟨5,5,by decide⟩
    | exact ⟨3,9,by decide⟩
    | exact ⟨3,11,by decide⟩
    | exact ⟨7,7,by decide⟩
    | exact ⟨3,13,by decide⟩
    | exact ⟨5,11,by decide⟩

private theorem crossing {q : ℕ} (hq : 3 ≤ q) (hne : ¬ Exceptional q) : Crossing q := by
  by_cases he : 2 ∣ q
  · obtain ⟨b,rfl⟩ := he
    by_cases he' : 2 ∣ b
    · rcases lt_or_ge b 50 with h|h
      · exact crossing_small (by omega) h he' hne
      · exact crossing_large h he'
    -- For b odd the square of b-2 is b+4 modulo 2b.
    have hb : 5 ≤ b := by unfold Exceptional at hne; omega
    have hc : (b-2).Coprime (2*b) := by
      rw [Nat.coprime_mul_iff_right, Nat.coprime_self_sub_left (by omega)]
      exact ⟨Nat.coprime_two_right.mpr (by rw [Nat.odd_iff]; omega),
        Nat.prime_two.coprime_iff_not_dvd.mpr he'⟩
    refine ⟨b-2,b-2,hc,hc,by omega,by omega,?_⟩
    have eq : (b-2)*(b-2) = b+4 + (b/2-2)*(2*b) := by
      have h₁ : b-2+2 = b := by omega
      have h₂ : 2*(b/2-2) + 5 = b := by omega
      nlinarith only [congrArg (fun x : ℕ => x*x) h₁,
        congrArg (fun x : ℕ => x*b) h₂, h₁]
    rw [eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (show b+4 < 2*b by omega)]
    omega
  have hl : 5 ≤ q := by unfold Exceptional at hne; omega
  have hc := Nat.prime_two.coprime_iff_not_dvd.mpr he
  have hq' : (q/2).Coprime q := by
    have ha : (q-1).Coprime q := by
      rw [Nat.coprime_self_sub_left (by omega)]
      exact Nat.coprime_one_left _
    exact ha.of_dvd_left ⟨2,by omega⟩
  refine ⟨2,q/2,hc,hq',by omega,by omega,?_⟩
  rw [Nat.mod_eq_of_lt (show 2*(q/2)<q by omega)]
  omega

section Units

variable {q : ℕ} [NeZero q]

omit [NeZero q] in
theorem one_mem (hq : 3 ≤ q) : 1 ∈ lower q := by
  change 2*(1 : ZMod q).val < q
  rw [ZMod.val_one'' (by omega)]
  omega

theorem neg_mem_iff (hq : 3 ≤ q) (u : (ZMod q)ˣ) : -u ∈ lower q ↔ u ∉ lower q := by
  have hu := ZMod.val_coe_unit_coprime u
  have hne : (u : ZMod q) ≠ 0 := by
    intro h
    rw [h,ZMod.val_zero,Nat.coprime_zero_left] at hu
    omega
  have hmid : 2*(u : ZMod q).val ≠ q := by
    intro h
    have he : (u : ZMod q).val = 1 := hu.eq_one_of_dvd ⟨2,by omega⟩
    omega
  change 2 * (-(u : ZMod q)).val < q ↔ ¬2 * (u : ZMod q).val < q
  rw [ZMod.neg_val, if_neg hne]
  omega

private theorem top_of_upper (hq : 3 ≤ q) {S : Subgroup (ZMod q)ˣ} (h : lower q ⊆ S)
    {u : (ZMod q)ˣ} (hu : u ∈ S) (hu' : u ∉ lower q) : S = ⊤ := by
  have hneg : (-1 : (ZMod q)ˣ) ∈ S := by
    have hnu := h ((neg_mem_iff hq u).mpr hu')
    simpa only [neg_mul, mul_inv_cancel] using S.mul_mem hnu (S.inv_mem hu)
  refine top_unique ?_
  intro v _
  by_cases hv : v ∈ lower q
  · exact h hv
  · simpa using S.mul_mem hneg (h ((neg_mem_iff hq v).mpr hv))

/-- A subgroup containing all lower residues is either the whole group or
exactly the lower half, in which case the modulus is exceptional. -/
theorem subgroup_dichotomy (hq : 3 ≤ q) (S : Subgroup (ZMod q)ˣ) (h : lower q ⊆ S) :
    S = ⊤ ∨ (Exceptional q ∧ (S : Set (ZMod q)ˣ) = lower q) := by
  by_cases ht : S = ⊤
  · exact .inl ht
  refine .inr ⟨?_,Set.Subset.antisymm (fun u hu => by
    by_contra hnu
    exact ht (top_of_upper hq h hu hnu)) h⟩
  by_contra he
  obtain ⟨i,j,hi,hj,hil,hjl,hij⟩ := crossing hq he
  have hi' : ZMod.unitOfCoprime i hi ∈ lower q := by
    change 2 * ((ZMod.unitOfCoprime i hi : ZMod q)).val < q
    rwa [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt (by omega : i < q)]
  have hj' : ZMod.unitOfCoprime j hj ∈ lower q := by
    change 2 * ((ZMod.unitOfCoprime j hj : ZMod q)).val < q
    rwa [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt (by omega : j < q)]
  apply ht
  apply top_of_upper hq h (S.mul_mem (h hi') (h hj'))
  change ¬2 * ((ZMod.unitOfCoprime i hi : ZMod q) *
    (ZMod.unitOfCoprime j hj : ZMod q)).val < q
  rw [ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime, ← Nat.cast_mul, ZMod.val_natCast]
  omega

/-- The exceptional half-sets are closed under multiplication. -/
private theorem mul_closed (he : Exceptional q) {u v : (ZMod q)ˣ}
    (hu : u ∈ lower q) (hv : v ∈ lower q) : u*v ∈ lower q := by
  have h : ∀ i j : Fin q, i.val.Coprime q → j.val.Coprime q → 2*i.val < q →
      2*j.val < q → 2*((i.val*j.val)%q) < q := by
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  change 2 * ((u : ZMod q) * (v : ZMod q)).val < q
  rw [ZMod.val_mul]
  exact h ⟨_,ZMod.val_lt _⟩ ⟨_,ZMod.val_lt _⟩
    (ZMod.val_coe_unit_coprime u) (ZMod.val_coe_unit_coprime v) hu hv

/-- Classification of the moduli for which the lower half generates all units. -/
theorem closure_eq_top_iff (hq : 3 ≤ q) :
    Subgroup.closure (lower q) = ⊤ ↔ ¬Exceptional q := by
  constructor
  · intro ht he
    have hn : (-1 : (ZMod q)ˣ) ∉ lower q := by
      rw [neg_mem_iff hq]
      exact not_not.mpr (one_mem hq)
    let S : Subgroup (ZMod q)ˣ := {
      carrier := lower q
      one_mem' := one_mem hq
      mul_mem' := mul_closed he
      inv_mem' := by
        intro u hu
        by_contra hv
        have hm := mul_closed he ((neg_mem_iff hq u⁻¹).mpr hv) hu
        exact hn (by simpa using hm)
    }
    have hsub : Subgroup.closure (lower q) ≤ S := (Subgroup.closure_le _).mpr (fun _ hx => hx)
    rw [ht] at hsub
    exact hn (hsub (Subgroup.mem_top _))
  · intro he
    exact (subgroup_dichotomy hq _ Subgroup.subset_closure).resolve_right fun h => he h.1

end Units


/-- A periodic, multiplicative function equal to one at every lower unit is
identically one on units or has kernel exactly the lower half. The latter
alternative forces one of the seven exceptional moduli. -/
theorem lower_character {q : ℕ} (hq : 3 ≤ q) (ψ : ℕ → ℤ)
    (mul : ∀ a b : ℕ, a.Coprime q → b.Coprime q → ψ (a*b) = ψ a * ψ b)
    (per : ∀ a b : ℕ, a.Coprime q → a ≡ b [MOD q] → ψ a = ψ b)
    (h : ∀ u : ℕ, 0 < u → 2*u < q → u.Coprime q → ψ u = 1) :
    (∀ u : ℕ, u.Coprime q → ψ u = 1) ∨
    (Exceptional q ∧ ∀ u : ℕ, u.Coprime q → (ψ u = 1 ↔ 2*(u%q) < q)) := by
  let : NeZero q := ⟨by omega⟩
  let f : (ZMod q)ˣ →* ℤ := {
    toFun u := ψ (u : ZMod q).val
    map_one' := by
      rw [Units.val_one,ZMod.val_one'' (by omega)]
      exact h _ (by decide) (by omega) (Nat.coprime_one_left _)
    map_mul' := by
      intro u v
      rw [Units.val_mul,ZMod.val_mul]
      have hu := ZMod.val_coe_unit_coprime u
      have hv := ZMod.val_coe_unit_coprime v
      exact (per _ _ (hu.mul_left hv) (Nat.mod_mod _ _).symm).symm.trans (mul _ _ hu hv)
  }
  have hh : lower q ⊆ f.ker := by
    intro u hu
    have hc := ZMod.val_coe_unit_coprime u
    have hpos : 0 < (u : ZMod q).val := by
      by_contra! hn
      rw [Nat.eq_zero_of_le_zero hn,Nat.coprime_zero_left] at hc
      omega
    exact h _ hpos hu hc
  have he (u : ℕ) (hu : u.Coprime q) : f (ZMod.unitOfCoprime u hu) = ψ u := by
    change ψ (ZMod.unitOfCoprime u hu : ZMod q).val = ψ u
    rw [ZMod.coe_unitOfCoprime,ZMod.val_natCast]
    exact (per _ _ hu (Nat.mod_mod _ _).symm).symm
  rcases subgroup_dichotomy hq f.ker hh with ht|⟨hex,hk⟩
  · left
    intro u hu
    rw [← he u hu, MonoidHom.ker_eq_top_iff.mp ht]
    rfl
  · refine .inr ⟨hex,fun u hu => ?_⟩
    rw [← he u hu, ← MonoidHom.mem_ker]
    change ZMod.unitOfCoprime u hu ∈ (f.ker : Set (ZMod q)ˣ) ↔ _
    rw [hk]
    change 2 * (ZMod.unitOfCoprime u hu : ZMod q).val < q ↔ _
    rw [ZMod.coe_unitOfCoprime,ZMod.val_natCast]

end TaylorGalois.HalfUnits
