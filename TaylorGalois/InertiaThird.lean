import TaylorGalois.InertiaShift
import TaylorGalois.PrimeSupplySmallBlock

/-!
# A prime progression estimate for denominator three

Primes of one residue modulo three correspond to indices j with
a+3j prime. When m is odd, indices divisible by m give a single
prime residue class modulo 6m. We bound their product by a shifted
factorial quotient.
-/

open Finset Nat TaylorGalois.Reciprocal TaylorGalois.PrimeSupply

namespace TaylorGalois.Primes.Third

variable {a : ℤ} {C n m r p d L e k : ℕ}

private theorem factorial_power {P : ℕ} (he : 0 < e) (hP : 0 < P) (hdiv : L ! ∣ d ^ L * P)
    (hsupp : ∀ p : ℕ, p.Prime → p ∣ d → p ^ (k * (L !).factorization p) ∣ e ^ L) :
    (L !) ^ k ∣ e ^ L * P ^ k := by
  rw [← Nat.factorization_prime_le_iff_dvd (by positivity) (by positivity)]
  intro p hp
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    ← hp.pow_dvd_iff_le_factorization (by positivity)]
  by_cases hd : p ∣ d
  · exact dvd_mul_of_dvd_left (hsupp p hp hd) _
  · apply dvd_mul_of_dvd_right
    rw [Nat.mul_comm, pow_mul]
    apply pow_dvd_pow_of_dvd
    apply ((hp.coprime_iff_not_dvd.mpr hd).pow_left _ |>.pow_right L).dvd_of_dvd_mul_left
    exact dvd_trans ((hp.pow_dvd_iff_le_factorization (factorial_ne_zero L)).mpr le_rfl) hdiv

private theorem factorial_run (t L : ℕ) :
    (∏ i ∈ range L, (t+1+i)) ≤ 2^(L+t) * L ! := by
  have he : (∏ i ∈ range L, (t+1+i)) * t ! = (L+t)! := by
    induction L with
    | zero => simp
    | succ L ih =>
      rw [prod_range_succ, Nat.mul_right_comm, ih, show L+1+t = L+t+1 by omega, Nat.factorial_succ]
      rw [Nat.mul_comm]
      congr 1
      omega
  apply Nat.le_of_mul_le_mul_right _ (factorial_pos t)
  rw [he, ← Nat.choose_mul_factorial_mul_factorial (show L ≤ L+t by omega),
    Nat.add_sub_cancel_left]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _))

private def missing (m : ℕ) := if m = 3 then 12 else 12*m

private theorem supp (m L p : ℕ) (hp : p.Prime) (hd : p ∣ 6*m) :
    p ^ (2 * (L !).factorization p) ∣ (missing m) ^ L := by
  have hv := factorization_factorial_le_div_pred hp L
  have hle := hv.trans (Nat.div_le_self _ _)
  by_cases he : p = 2
  · subst p
    apply Nat.pow_dvd_of_le_of_pow_dvd (Nat.mul_le_mul_left 2 hle)
    rw [pow_mul]
    apply pow_dvd_pow_of_dvd
    unfold missing
    split <;> omega
  have hp3 : 2 ≤ p - 1 := by have := hp.two_le; omega
  have hl := (Nat.mul_le_mul hp3 hv).trans (Nat.mul_div_le L (p - 1))
  apply Nat.pow_dvd_of_le_of_pow_dvd hl
  apply pow_dvd_pow_of_dvd
  unfold missing
  split
  · subst m
    have h9 : p ∣ 3^2 :=
      (hp.dvd_mul.mp (show p ∣ 2*3^2 from hd)).resolve_left (fun h =>
        he (((Nat.dvd_prime Nat.prime_two).mp h).resolve_left hp.ne_one))
    exact dvd_trans (hp.dvd_of_dvd_pow h9) (by decide)
  · rw [show 12*m = 2*(6*m) by omega]
    exact dvd_mul_of_dvd_right hd _

private theorem missing_cost (hm : 3 ≤ m) :
    missing m * (6*m)^2 ≤ 2^(5*m-3) := by
  rcases eq_or_lt_of_le hm with h|h
  · subst m; decide
  have h' : 4 ≤ m := h
  rw [missing,if_neg (by omega : m ≠ 3)]
  clear h hm
  induction m, h' using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [show 5*(m+1)-3 = 5*m-3+5 by omega,pow_add]
    apply le_trans _ (Nat.mul_le_mul_right _ ih)
    have hpow := Nat.pow_le_pow_left (show m+1 ≤ 2*m by omega) 3
    nlinarith

private theorem cost_progression {u t : ℕ} (hm : 3 ≤ m) (hu : 0 < u)
    (hbound : u ≤ 6*m*(t+1)) {s : Finset ℕ}
    (hs : ∀ p ∈ s, p.Prime ∧ L < p ∧ ∃ i < L, p = u+6*m*i) :
    (∏ p ∈ s, p)^2 ≤ 2^((5*m-3)*L+(L+t)*2) := by
  let P := ∏ i ∈ range L, (u+6*m*i)
  have hp : 0 < P := prod_pos (fun _ _ => by omega)
  have hd : L ! ∣ (6*m)^L * P := by
    simpa only [P,← Int.natCast_mul,← Int.natCast_add,Int.natAbs_natCast] using
      step_factorial (u:ℤ) (6*m) L
  have he : 0 < missing m := by unfold missing; split <;> omega
  have hf := factorial_power he hp hd (supp m L)
  have hs' : ∏ p ∈ s, p ∣ P := by
    apply prod_primes_dvd _ fun p hp => (hs p hp).1.prime
    intro p hp
    obtain ⟨_,_,i,hi,rfl⟩ := hs p hp
    exact dvd_prod_of_mem (fun i => u+6*m*i) (mem_range.mpr hi)
  have hc : (∏ p ∈ s, p).Coprime (L !) := by
    apply Nat.Coprime.prod_left
    intro p hp
    obtain ⟨hpr,hl,_⟩ := hs p hp
    exact hpr.coprime_iff_not_dvd.mpr (mt hpr.dvd_factorial.mp hl.not_ge)
  have hdiv := ((hc.pow_left 2).pow_right 2).mul_dvd_of_dvd_of_dvd
    (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hs' 2) _) hf
  have hP : P ≤ (6*m)^L * (2^(L+t) * L !) := by
    calc
      _ ≤ ∏ i ∈ range L, (6*m*(t+1+i)) := by
        apply prod_le_prod'
        intro i hi
        rw [Nat.mul_add]
        exact Nat.add_le_add_right hbound _
      _ ≤ _ := by
        rw [prod_mul_distrib,prod_const,card_range]
        exact Nat.mul_le_mul_left _ (factorial_run t L)
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (factorial_pos L) 2)
  apply le_trans (Nat.le_of_dvd (by positivity) hdiv)
  apply le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hP 2))
  rw [pow_add 2 ((5*m-3)*L), pow_mul 2 (5*m-3), pow_mul 2 (L+t)]
  apply le_trans _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (missing_cost hm) L)))
  rw [mul_pow (missing m), ← pow_mul (6*m) 2 L, Nat.mul_comm 2 L, pow_mul (6*m)]
  apply le_of_eq
  ring

private theorem concentrated (hn : 2^80 ≤ n) (hm : 3 ≤ m) (hsm : m ≤ n.sqrt)
    {s : Finset ℕ} {x : ℤ} (hs : ∀ p ∈ s, p.Prime ∧ n+1 < p ∧ p ≤ 3*n ∧
      ∃ i : ℕ, (p:ℤ) = x + ((6*m:ℕ):ℤ) * i) :
    (∏ p ∈ s, p)^2 ≤ 2^(168*n/100) := by
  let d := 6*m
  let r := ((x-n-1) % d).toNat
  let u := n+1+r
  let L := (2*n)/d+1
  let t := L/2+1
  have hd : 0 < d := by unfold d; omega
  have hr : r < d := by
    unfold r
    have := Int.emod_lt_of_pos (x-n-1) (show (0:ℤ) < d by omega)
    omega
  have hdiv := Nat.mul_div_le (2*n) d
  have hLu : d*L ≤ 2*n+d := by unfold L; rw [Nat.mul_succ]; omega
  have hLl : 2*n < d*L := by
    have := Nat.mod_lt (2*n) hd
    have := Nat.mod_add_div (2*n) d
    unfold L
    rw [Nat.mul_succ]
    omega
  have hb : u ≤ 6*m*(t+1) := by
    have h := Nat.mul_le_mul_left d (show L ≤ 2*t by unfold t; omega)
    rw [Nat.mul_left_comm d 2] at h
    change u ≤ d*(t+1)
    rw [Nat.mul_succ]
    unfold u
    omega
  have huv : 0 < u := by unfold u; omega
  have hs' (p : ℕ) (hp : p ∈ s) : p.Prime ∧ L < p ∧ ∃ i < L, p = u+6*m*i := by
    obtain ⟨hp',hl,hu',i,hi⟩ := hs p hp
    have hL : L ≤ n+1 := by
      have h : (2*n)/d ≤ n :=
        (Nat.div_le_div_left (show 2 ≤ d by unfold d; omega) (by decide)).trans (by omega)
      unfold L; omega
    refine ⟨hp',by omega,(p-n-1)/d,Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)),?_⟩
    have hcast : ((p-n-1:ℕ):ℤ) = x-n-1 + d * (i:ℤ) := by
      rw [Int.ofNat_sub (by omega), Int.ofNat_sub (by omega),hi]
      unfold d
      push_cast
      ring
    have he : (p-n-1)%d = r := by
      unfold r
      rw [← Int.add_mul_emod_self_left (x-n-1) (d:ℤ) (i:ℤ), ← hcast,
        ← Int.natCast_emod, Int.toNat_natCast]
    have h := Nat.mod_add_div (p-n-1) d
    rw [he] at h
    change p = u+d*((p-n-1)/d)
    unfold u
    omega
  apply le_trans (cost_progression hm huv hb hs')
  apply Nat.pow_le_pow_right (by decide)
  have hsmall := (Nat.mul_le_mul_right n.sqrt (show 10000 ≤ n.sqrt by
    have := Shift.sqrt_bound hn; omega)).trans (Nat.sqrt_le n)
  have hcost := Nat.mul_le_mul_right L (show 5*m-3+3=5*m by omega).le
  rw [Nat.add_mul, Nat.mul_assoc 5] at hcost
  unfold d at hLu
  rw [Nat.mul_assoc 6] at hLu
  unfold t
  omega

private theorem parity_shift (hm : Odd m) (hp : Odd p) {j : ℕ}
    (he : (p:ℤ) = a + 3 * j) (hd : m ∣ j) :
    ∃ i : ℕ, (p:ℤ) = (a + ((3*m:ℕ):ℤ) * (if a%2 = 0 then 1 else 0)) +
      ((6*m:ℕ):ℤ) * i := by
  obtain ⟨w,rfl⟩ := hd
  have hm' : m%2 = 1 := Nat.odd_iff.mp hm
  have hw : ((w%2:ℕ):ℤ) = (if a%2 = 0 then 1 else 0) := by
    have hp' := Nat.odd_iff.mp hp
    have hj : (m*w)%2 = w%2 := by rw [Nat.mul_mod,hm',one_mul,Nat.mod_mod]
    split <;> omega
  refine ⟨w/2, ?_⟩
  rw [he, ← hw, Int.natCast_mul]
  have hw' : (w:ℤ) = (w%2:ℕ) + 2*((w/2:ℕ):ℤ) := by omega
  push_cast at hw' ⊢
  linear_combination 3*(m:ℤ)*hw'

private theorem discard_cost {s : Finset ℕ} (hn : 2^80 ≤ n)
    (hc : s.card ≤ 3*n.sqrt) (hu : ∀ p ∈ s, p ≤ 3*n) :
    (∏ p ∈ s, p) ≤ 2^(n/1024) := by
  have h₁ := Shift.sqrt_bound hn
  have h₂ := (Nat.mul_le_mul_right n.sqrt h₁).trans (Nat.sqrt_le n)
  have hv := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hb : 3*n ≤ 2^(2*(Nat.log 2 n + 2)) := by
    have he := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show Nat.log 2 n + 1 + 2 ≤ 2*(Nat.log 2 n+2) by omega)
    rw [pow_add 2 (Nat.log 2 n + 1)] at he
    omega
  calc
    _ ≤ ∏ _p ∈ s, 2^(2*(Nat.log 2 n + 2)) := prod_le_prod' fun p hp => (hu p hp).trans hb
    _ ≤ _ := by
      rw [prod_const, ← pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      rw [Nat.le_div_iff_mul_le (by decide)]
      apply le_trans _ ((Nat.mul_le_mul_left (Nat.log 2 n+2)
        (show 2*s.card*1024 ≤ 10000*n.sqrt by omega)).trans (le_trans (le_of_eq (by ring)) h₂))
      apply le_of_eq
      ring

private theorem unique_index (ha : a.natAbs.Coprime 3) (hn : bound a 3 C ≤ n)
    {j q : ℕ} (hp : Witness a 3 n p j) (hq : Witness a 3 n q j) : p = q := by
  by_contra hne
  have hd {v : ℕ} (w : Witness a 3 n v j) : v ∣ (a + 3*(j:ℤ)).natAbs := by
    rw [← Int.natCast_dvd]
    obtain ⟨c,_,he⟩ := w.special
    norm_num at he
    rw [he]
    exact dvd_mul_left _ _
  have hx : 0 < (a+3*(j:ℤ)).natAbs := by
    rw [Int.natAbs_pos]
    have := nonintegral ha (by decide)
    omega
  have hu : (a+3*(j:ℤ)).natAbs ≤ (n+1)*n := by
    have := hp.le
    unfold bound at hn
    have hh := Nat.mul_le_mul_right n (show 4 ≤ n+1 by omega)
    omega
  exact no_double hx hu hp.large hq.large
    (((Nat.coprime_primes hp.prime hq.prime).mpr hne).mul_dvd_of_dvd_of_dvd (hd hp) (hd hq))

private theorem trim (ha : a.natAbs.Coprime 3) (hn : bound a 3 C ≤ n)
    {S : Finset ℕ} {Q : ℕ → ℕ → Prop} (hr : n/r ≤ n.sqrt)
    (hs : ∀ p ∈ S, p ≤ 3*n ∧ n+C < p ∧ ∃ j, Witness a 3 n p j ∧ Q p j) :
    ∃ T : Finset ℕ, (∏ p ∈ S, p) ≤ 2^(n/1024) * ∏ p ∈ T, p ∧
      ∀ p ∈ T, p ≤ 3*n ∧ n+C < p ∧
        ∃ j, Witness a 3 n p j ∧ Q p j ∧ 2 ≤ j ∧ j+2 ≤ n ∧ ¬r ∣ j := by
  have hn' : 2^80 ≤ n := by unfold bound at hn; omega
  obtain ⟨s,hcard,hgood⟩ := exclude_multiple hn' hr
  choose! f hw hq using fun p hp => (hs p hp).2.2
  have hc : (S.filter fun p => f p ∈ s).card ≤ 3*n.sqrt := by
    apply le_trans _ hcard
    refine card_le_card_of_injOn f (fun _ hp => (mem_filter.mp hp).2) ?_
    intro p hp q hq' he
    exact unique_index ha hn (hw p (mem_filter.mp hp).1)
      (he.symm ▸ hw q (mem_filter.mp hq').1)
  refine ⟨S.filter fun p => f p ∉ s,?_,?_⟩
  · rw [← prod_filter_mul_prod_filter_not S (fun p => f p ∈ s)]
    exact Nat.mul_le_mul_right _ (discard_cost hn' hc (fun p hp => (hs p (mem_filter.mp hp).1).1))
  intro p hp
  obtain ⟨hs',hout⟩ := mem_filter.mp hp
  have w := hw p hs'
  exact ⟨(hs p hs').1,(hs p hs').2.1,f p,w,hq p hs',hgood _ w.le w.pos hout⟩

theorem avoid_even (ha : a.natAbs.Coprime 3) (hn : bound a 3 C ≤ n)
    (he : 2 ∣ m) (hr : n/r ≤ n.sqrt)
    (hw : ∃ S : Finset ℕ, 2^(n/1024) < ∏ p ∈ S, p ∧
      ∀ p ∈ S, p ≤ 3*n ∧ n+C < p ∧ ∃ j : ℕ, Witness a 3 n p j ∧ Odd j) :
    ∃ p j : ℕ, Witness a 3 n p j ∧ n+C < p ∧ 2 ≤ j ∧ j+2 ≤ n ∧ ¬m ∣ j ∧ ¬r ∣ j := by
  obtain ⟨S,hbig,hS⟩ := hw
  obtain ⟨T,hprod,hT⟩ := trim ha hn (S:=S) (Q:=fun _ j => Odd j) hr
    hS
  have ht : T.Nonempty := by
    by_contra! h
    rw [h,prod_empty,mul_one] at hprod
    exact hbig.not_ge hprod
  obtain ⟨p,hp⟩ := ht
  obtain ⟨_,hl,j,w,ho,hj,hk,hrj⟩ := hT p hp
  exact ⟨p,j,w,hl,hj,hk,fun h => (Nat.not_even_iff_odd.mpr ho)
    (even_iff_two_dvd.mpr (he.trans h)),hrj⟩

theorem avoid_odd (ha : a.natAbs.Coprime 3) (hn : bound a 3 C ≤ n)
    (hm : 3 ≤ m) (ho : Odd m) (hsm : m ≤ n.sqrt) (hr : n/r ≤ n.sqrt)
    (hw : ∀ v : ℕ, v = 1 ∨ v = 2 → 2^(85*n/100) <
      ∏ p ∈ (Ioc (101*n/100) (299*n/100)).filter (fun p => p.Prime ∧ p%3 = v), p) :
    ∃ p j : ℕ, Witness a 3 n p j ∧ n+C < p ∧ 2 ≤ j ∧ j+2 ≤ n ∧ ¬m ∣ j ∧ ¬r ∣ j := by
  let v := (a%3).toNat
  have hv : v = 1 ∨ v = 2 := by
    have := nonintegral ha (by decide)
    unfold v
    omega
  let S := (Ioc (101*n/100) (299*n/100)).filter (fun p => p.Prime ∧ p%3 = v)
  have hS : 2^(85*n/100) < ∏ p ∈ S, p := hw v hv
  have hn' := hn
  unfold bound at hn'
  have hs (p : ℕ) (hp : p ∈ S) :
      p ≤ 3*n ∧ n+C < p ∧ ∃ j, Witness a 3 n p j ∧
        ((p:ℤ) = a + 3*j ∧ n+1 < p) := by
    obtain ⟨hl,hp',he⟩ := mem_filter.mp hp
    have := mem_Ioc.mp hl
    unfold v at he
    let j := ((p:ℤ)-a).toNat/3
    have hj : (p:ℤ) = a + 3*j := by unfold j; omega
    refine ⟨by omega,by omega,j,⟨hp',by omega,?_,by omega,by omega,1,?_,by omega⟩,hj,by omega⟩
    · exact fun h => Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (by omega : 3 < p)
        (Int.natCast_dvd_natCast.mp h)
    intro hd
    rw [Int.natCast_dvd] at hd
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by simp; omega) hd
  obtain ⟨T,hprod,hT⟩ := trim ha hn (S:=S)
    (Q:=fun p j => (p:ℤ) = a + 3*j ∧ n+1 < p) hr hs
  by_contra hbad
  have hupper : (∏ p ∈ T, p)^2 ≤ 2^(168*n/100) := by
    apply concentrated (by omega) hm hsm
      (x:=a + ((3*m:ℕ):ℤ) * (if a%2 = 0 then 1 else 0))
    intro p hp
    obtain ⟨hu,hl,j,w,⟨he,hl'⟩,hj,hk,hrj⟩ := hT p hp
    have hd : m ∣ j := by_contra fun h => hbad ⟨p,j,w,hl,hj,hk,h,hrj⟩
    have hp' := w.prime.eq_two_or_odd
    exact ⟨w.prime,hl',hu,parity_shift ho (Nat.odd_iff.mpr (by omega)) he hd⟩
  have he := Nat.pow_lt_pow_left (hS.trans_le hprod) (by decide : 2 ≠ 0)
  rw [mul_pow] at he
  have h := he.trans_le (Nat.mul_le_mul_left _ hupper)
  rw [← pow_mul, ← pow_mul, ← pow_add] at h
  exact h.not_ge (Nat.pow_le_pow_right (by decide) (by omega))

end TaylorGalois.Primes.Third
