import TaylorGalois.FactorialDegree

/-! # The small-factor obstruction for factorial powers

At a prime not dividing the factorial exponent, any factor of degree
smaller than that prime is confined to the horizontal Newton edge.
-/

noncomputable section
namespace TaylorGalois.Factorial
open Polynomial Finset Reciprocal Tail
open scoped Classical

variable {K : Type*} [Field K] {v : DiscreteOrder K}

/-- A partial Newton chain ending at zero already controls the right
endpoint of the corresponding factor interval. -/
theorem factor_interval_right_dvd_of_chain {f : K[X]} {m D : ℕ}
    (A B : ℕ → ℕ) (V : ℕ → ℕ) (W : ℕ → ℤ)
    (hA : ∀ i ≤ m, 0 < A i)
    (hslope : ∀ i < m, B i * A (i+1) < B (i+1) * A i)
    (hedge : ∀ i ≤ m, WeightInterval v (a := A i) (b := B i)
      f (V (i+1)) (V i) (W i))
    (hend : V (m+1) = 0)
    (hD : ∀ i ≤ m, D ∣ A i / (A i).gcd (B i))
    {g : K[X]} (hg : g ∣ f) {l r : ℕ} {w : ℤ}
    (Hg : WeightInterval v (a := A 0) (b := B 0) g l r w) : D ∣ r := by
  obtain ⟨q, rfl⟩ := hg
  have hprod : g*q ≠ 0 := fun hz => (hedge 0 (Nat.zero_le _)).right_ne (by simp [hz])
  obtain ⟨hg0, hq0⟩ := mul_ne_zero_iff.mp hprod
  have hgI (i : ℕ) := exists_weightInterval (v := v) (a := A i) (b := B i) g hg0
  have hqI (i : ℕ) := exists_weightInterval (v := v) (a := A i) (b := B i) q hq0
  choose L R T H using hgI
  choose L' R' T' H' using hqI
  have hLR (i : ℕ) (hi : i ≤ m) :
      V (i+1) = L i+L' i ∧ V i = R i+R' i := by
    have hz := (hedge i hi).unique ((H i).mul (by exact_mod_cast hA i hi) (H' i))
    exact ⟨hz.1, hz.2.1⟩
  have hnext (i : ℕ) (hi : i < m) : L i = R (i+1) := by
    have hab : (B i : ℤ) * A (i+1) < B (i+1) * A i := by exact_mod_cast hslope i hi
    have h1 := weightInterval_ordered (v := v) (by exact_mod_cast hA i hi.le)
      (by exact_mod_cast hA (i+1) hi) hab (H i) (H (i+1))
    have h2 := weightInterval_ordered (v := v) (by exact_mod_cast hA i hi.le)
      (by exact_mod_cast hA (i+1) hi) hab (H' i) (H' (i+1))
    have h3 := (hLR i hi.le).1
    have h4 := (hLR (i+1) hi).2
    omega
  have hlast : L m = 0 := by
    have h := (hLR m le_rfl).1
    rw [hend] at h
    omega
  have hlen (i : ℕ) (hi : i ≤ m) : D ∣ R i - L i :=
    (hD i hi).trans (weightInterval_length_dvd (hA i hi) (H i))
  have hdiv (j : ℕ) (hj : j ≤ m) : D ∣ R (m-j) := by
    induction j with
    | zero => simpa [hlast] using hlen m le_rfl
    | succ j ih =>
      have hjm : j ≤ m := by omega
      have hidx : m-(j+1) < m := by omega
      have he : m-(j+1)+1 = m-j := by omega
      have hn := hnext (m-(j+1)) hidx
      rw [he] at hn
      have hd := dvd_add (hlen (m-(j+1)) (by omega)) (hn ▸ ih hjm)
      rwa [Nat.sub_add_cancel (H (m-(j+1))).le] at hd
  have hzero : R 0 = r := ((H 0).unique Hg).2.1
  simpa [hzero] using hdiv m le_rfl

variable {p k n : ℕ} [Fact p.Prime] {ε : ℕ → ℚ}

private theorem factorial_slope_increasing (hk : 0 < k) (r : ℕ) :
    (k * padicValNat p (p^r).factorial) * p^(r+1) <
      (k * padicValNat p (p^(r+1)).factorial) * p^r := by
  have hp := (Fact.out : p.Prime).pos
  have hq : 0 < p^r := pow_pos hp _
  have he := factorial_prime_power (p := p) (r := r)
  have hpp : p-1+1=p := Nat.sub_add_cancel (Fact.out : p.Prime).one_lt.le
  have hqq : p^r-1+1=p^r := Nat.sub_add_cancel hq
  have hlt : padicValNat p (p^r).factorial * p <
      padicValNat p (p^r).factorial + p^r := by
    calc
      _ = (p-1) * padicValNat p (p^r).factorial + padicValNat p (p^r).factorial := by
        conv_lhs => arg 2; rw [← hpp]
        ring
      _ = p^r-1+padicValNat p (p^r).factorial := by rw [he]
      _ < _ := by omega
  have hm := Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hlt hq) hk
  rw [pow_succ', padicValNat_factorial_mul]
  simpa [mul_assoc, mul_comm, mul_left_comm] using hm


/-- An index on any positive-slope factorial edge is divisible by the prime
when the prime does not divide the exponent. -/
theorem positive_edge_right_dvd (hε : Signs ε) (hk : 0 < k) (hpk : ¬ p ∣ k)
    {g : ℚ[X]} (hg : g ∣ sectionPoly k n ε) {l r : ℕ} {w : ℤ}
    (H : WeightInterval (pOrder p) (a := p) (b := k) g l r w) : p ∣ r := by
  have hv : padicValNat p p.factorial=1 := by
    simpa using (padicValNat_factorial_mul (p := p) 1)
  let A : ℕ → ℕ := fun i => p^(1+i)
  let B : ℕ → ℕ := fun i => k * padicValNat p (p^(1+i)).factorial
  let V : ℕ → ℕ := fun i => vertex p n (1+i)
  let W : ℕ → ℤ := fun i => -(k : ℤ)*p^(1+i)*padicValNat p (n / p^(1+i)).factorial
  apply factor_interval_right_dvd_of_chain (v := pOrder p) (m := n)
    (l := l) (r := r) (w := w) A B V W
    (fun i _ => pow_pos (Fact.out : p.Prime).pos _) ?_ ?_ ?_ ?_ hg ?_
  · intro i _
    simpa [A,B,Nat.add_assoc] using factorial_slope_increasing (p := p) hk (1+i)
  · intro i _
    simpa [A,B,V,W,Nat.add_assoc] using sectionPoly_edge (n := n) (p := p) hε hk (1+i)
  · have hlt : n < p^(1+(n+1)) :=
      (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).trans_le
        (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega))
    simp [V,vertex,Nat.div_eq_of_lt hlt]
  · intro i _
    change p ∣ p^(1+i) / (p^(1+i)).gcd (k * padicValNat p (p^(1+i)).factorial)
    rw [Nat.gcd_mul_left_right_of_gcd_eq_one
      (factorial_prime_power_coprime (p := p) (r := 1+i))]
    have hc : (p^(1+i)).Coprime k :=
      ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hpk).pow_left _
    rw [hc,Nat.div_one]
    exact dvd_pow_self _ (by omega)
  · simpa [A,B,hv] using H

/-- All factors of degree less than `p` fit in the horizontal edge, whose
length is exactly `n % p`. -/
theorem small_factor_degree_le_mod (hε : Signs ε) (hk : 0 < k) (hpk : ¬ p ∣ k)
    {g : ℚ[X]} (hg : g ∣ sectionPoly k n ε) (hgp : g.natDegree < p) :
    g.natDegree ≤ n % p := by
  have hv : padicValNat p p.factorial=1 := by
    simpa using (padicValNat_factorial_mul (p := p) 1)
  obtain ⟨q,he⟩ := hg
  have hf := sectionPoly_ne_zero (k := k) (n := n) hε
  have hg0 : g ≠ 0 := fun hz => hf (by rw [he,hz,zero_mul])
  have hq0 : q ≠ 0 := fun hz => hf (by rw [he,hz,mul_zero])
  obtain ⟨l,r,w,H⟩ := exists_weightInterval (v := pOrder p) (a := p) (b := k) g hg0
  obtain ⟨l',r',w',H'⟩ := exists_weightInterval (v := pOrder p) (a := p) (b := k) q hq0
  have hdr := positive_edge_right_dvd hε hk hpk ⟨q,he⟩ H
  have hr : r=0 := Nat.eq_zero_of_dvd_of_lt hdr
    ((le_natDegree_of_ne_zero H.right_ne).trans_lt hgp)
  obtain ⟨L,R,W,H₀⟩ := exists_weightInterval (v := pOrder p) (a := 1) (b := 0) g hg0
  obtain ⟨L',R',W',H₀'⟩ := exists_weightInterval (v := pOrder p) (a := 1) (b := 0) q hq0
  have Hf₀ : WeightInterval (pOrder p) (a := 1) (b := 0)
      (g*q) (p*(n/p)) n (-(k : ℤ)*padicValNat p n.factorial) := by
    simpa [vertex,he] using sectionPoly_edge (n := n) (p := p) hε hk 0
  have Hf₁ : WeightInterval (pOrder p) (a := p) (b := k)
      (g*q) (vertex p n 2) (p*(n/p))
      (-(k : ℤ)*p*padicValNat p (n/p).factorial) := by
    simpa [vertex,he,hv] using sectionPoly_edge (n := n) (p := p) hε hk 1
  have h₀ := Hf₀.unique (H₀.mul (by decide) H₀')
  have h₁ := Hf₁.unique (H.mul (by exact_mod_cast (Fact.out : p.Prime).pos) H')
  have horder := weightInterval_ordered (v := pOrder p) (by decide : (0 : ℤ)<1)
    (by exact_mod_cast (Fact.out : p.Prime).pos : (0 : ℤ)<p)
    (by simpa only [zero_mul,mul_one] using
      (show (0 : ℤ)<k by exact_mod_cast hk) : (0 : ℤ)*p<(k : ℤ)*1) H₀' H'
  have hL : L=0 := by omega
  have hd : g.natDegree+q.natDegree=n := by
    rw [←natDegree_mul hg0 hq0,←he,sectionPoly_degree hε]
  have hR : R=g.natDegree := by
    have hR₀ := le_natDegree_of_ne_zero H₀.right_ne
    have hR₀' := le_natDegree_of_ne_zero H₀'.right_ne
    omega
  have hL' := H₀'.le
  have hmod := Nat.mod_add_div n p
  omega

end TaylorGalois.Factorial
