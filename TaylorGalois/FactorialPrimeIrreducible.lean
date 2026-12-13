import TaylorGalois.FactorialDegree
import Mathlib.NumberTheory.Bertrand

/-! # Prime-window irreducibility and the complete squared-factorial family -/

noncomputable section
namespace TaylorGalois.Factorial
open Polynomial Finset Reciprocal Tail
open scoped Classical

variable {K : Type*} [Field K] {v : DiscreteOrder K}

/-- A first edge of prime length and coprime height must be carried entirely
by one of two polynomial factors. -/
theorem prime_edge_factor_large {f g : K[X]} {p k : ℕ} (hp : p.Prime)
    (hcop : p.Coprime k) {w : ℤ}
    (h : WeightInterval v (a := p) (b := k) (f*g) 0 p w) :
    p ≤ f.natDegree ∨ p ≤ g.natDegree := by
  have hfg : f*g ≠ 0 := fun hz => h.left_ne (by simp [hz])
  obtain ⟨hf,hg⟩ := mul_ne_zero_iff.mp hfg
  obtain ⟨l,r,t,H⟩ := exists_weightInterval (v := v) (a := p) (b := k) f hf
  obtain ⟨l',r',t',H'⟩ := exists_weightInterval (v := v) (a := p) (b := k) g hg
  obtain ⟨hl,hr,_⟩ := h.unique (H.mul (by exact_mod_cast hp.pos) H')
  have hl0 : l=0 := by omega
  have hd := weightInterval_length_dvd hp.pos H
  rw [hcop, Nat.div_one, hl0, Nat.sub_zero] at hd
  by_cases hr0 : r=0
  · have hr' : r'=p := by omega
    right
    rw [← hr']
    exact le_natDegree_of_ne_zero H'.right_ne
  · left
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hr0) hd).trans
      (le_natDegree_of_ne_zero H.right_ne)

variable {p k n : ℕ} {ε : ℕ → ℚ}

/-- A prime strictly between half the degree and the degree gives an edge
of length `p` and height `k`. -/
theorem sectionPoly_large_prime_edge (hp : p.Prime) (hε : Signs ε)
    (hk : 0 < k) (hl : p ≤ n) (hu : n < 2*p) :
    WeightInterval (@pOrder p ⟨hp⟩) (a := p) (b := k)
      (sectionPoly k n ε) 0 p 0 := by
  let : Fact p.Prime := ⟨hp⟩
  have hdiv : n/p=1 := by
    apply Nat.div_eq_of_lt_le (by simpa using hl)
    simpa [mul_comm] using hu
  have hsq : n < p^2 := lt_of_lt_of_le hu (by nlinarith [hp.two_le])
  have hv : padicValNat p p.factorial = 1 := by
    simpa using (padicValNat_factorial_mul (p := p) 1)
  have h := sectionPoly_edge (p := p) (n := n) hε hk 1
  simpa [vertex, Nat.div_eq_of_lt hsq, hdiv, hv] using h

/-- A prime close enough to the degree excludes every possible proper
factor, using the exact global degree obstruction. -/
theorem irreducible_of_prime (hε : Signs ε) (hk : 0 < k)
    (hp : p.Prime) (hkp : k < p) (hl : p ≤ n) (hu : n < 2*p)
    (hgap : n-p < n / n.gcd k) : Irreducible (sectionPoly k n ε) := by
  have hn : 0 < n := hp.pos.trans_le hl
  have hf := sectionPoly_ne_zero (k := k) (n := n) hε
  have hd := sectionPoly_degree (k := k) (n := n) hε
  have hcop : p.Coprime k := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk hkp)
  refine ⟨?_, ?_⟩
  · intro hu'
    have hz := natDegree_eq_zero_of_isUnit hu'
    omega
  · intro g h he
    have hgn : g ≠ 0 := fun hz => hf (by rw [he,hz,zero_mul])
    have hhn : h ≠ 0 := fun hz => hf (by rw [he,hz,mul_zero])
    by_cases hg0 : g.natDegree=0
    · exact Or.inl (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hgn,hg0]; simp))
    by_cases hh0 : h.natDegree=0
    · exact Or.inr (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hhn,hh0]; simp))
    have hgl := Nat.le_of_dvd (Nat.pos_of_ne_zero hg0) (factor_degree hε hk hn ⟨h,he⟩)
    have hhl := Nat.le_of_dvd (Nat.pos_of_ne_zero hh0)
      (factor_degree hε hk hn (g := h) ⟨g, he.trans (mul_comm _ _)⟩)
    have hsum : g.natDegree+h.natDegree=n := by rw [←natDegree_mul hgn hhn, ←he,hd]
    have H := sectionPoly_large_prime_edge hp hε hk hl hu
    rw [he] at H
    rcases prime_edge_factor_large hp hcop H with hlarge | hlarge <;> omega

/-- All signed squared-factorial sections of degree at least three are
irreducible. The proof uses Bertrand's postulate, not a finite search. -/
theorem squared_irreducible (hε : Signs ε) (hn : 3 ≤ n) :
    Irreducible (sectionPoly 2 n ε) := by
  by_cases hc : n.Coprime 2
  · exact irreducible_of_coprime hε (by decide) (by omega) hc
  have hg : n.gcd 2 = 2 := by
    have hdiv := Nat.gcd_dvd_right n 2
    have h := (Nat.dvd_prime Nat.prime_two).mp hdiv
    rcases h with h | h
    · exact (hc h).elim
    · exact h
  have h2n : 2 ∣ n := hg ▸ Nat.gcd_dvd_left n 2
  have he : n/2*2=n := Nat.div_mul_cancel h2n
  obtain ⟨p,hp,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul (n/2) (by omega)
  apply irreducible_of_prime hε (by decide) hp (by omega) (by omega) (by omega)
  rw [hg]
  omega

/-- The one-degree case, including every positive factorial exponent. -/
theorem linear_irreducible (hε : Signs ε) (k : ℕ) :
    Irreducible (sectionPoly k 1 ε) := by
  apply irreducible_of_degree_eq_one
  rw [degree_eq_natDegree (sectionPoly_ne_zero hε), sectionPoly_degree hε]
  rfl

/-- The single positive squared-factorial exception is exactly a square. -/
theorem squared_degree_two :
    sectionPoly 2 2 (fun _ => 1) = (1 + C (1/2 : ℚ) * X)^2 := by
  have hhalf : (C (1/2 : ℚ) : ℚ[X]) * 2 = 1 := by
    calc
      _ = C (1/2 : ℚ) * C 2 := by rw [map_ofNat]
      _ = C ((1/2 : ℚ) * 2) := C_mul.symm
      _ = 1 := by norm_num
  have hsquare : (C (1/2 : ℚ) : ℚ[X])^2 = C (1/4 : ℚ) := by
    rw [← C_pow]
    norm_num
  norm_num [sectionPoly, sum_range_succ, Nat.factorial_succ, ← C_mul_X_pow_eq_monomial]
  ring_nf
  rw [hsquare, mul_assoc X (C (1/2 : ℚ)) 2, hhalf, mul_one]

/-- Complete positive squared-factorial irreducibility classification. -/
theorem squared_irreducible_iff (hn : 0 < n) :
    Irreducible (sectionPoly 2 n (fun _ => 1)) ↔ n ≠ 2 := by
  have hsign : Signs (fun _ : ℕ => (1 : ℚ)) := fun _ => Or.inl rfl
  constructor
  · intro hi htwo
    subst n
    rw [squared_degree_two] at hi
    exact not_irreducible_pow (by decide : (2 : ℕ) ≠ 1) hi
  · intro hne
    by_cases h1 : n=1
    · subst n
      exact linear_irreducible hsign 2
    · exact squared_irreducible hsign (by omega)

end TaylorGalois.Factorial
