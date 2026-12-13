import TaylorGalois.FactorialSmallFactors
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.BigOperators.Associated

/-!
# A Sylvester--Schur route to factorial-power irreducibility

The factor-degree obstruction and the complete Newton chain reduce
irreducibility above the exponent to Sylvester's consecutive-integer theorem.
-/

noncomputable section
namespace TaylorGalois.Factorial
open Polynomial Finset
open scoped Classical

/-- The purely algebraic consequence of the Sylvester--Schur theorem.
The numerical prime-divisor statement is explicit here so the dependence
on its separate arithmetic proof can be audited. -/
theorem irreducible_of_sylvester
    (hSylvester : ∀ {N r : ℕ}, 0 < r → r < N →
      ∃ p : ℕ, p.Prime ∧ r < p ∧ p ∣ N.ascFactorial r)
    {k n : ℕ} {ε : ℕ → ℚ} (hε : Signs ε) (hk : 0 < k) (hkn : k < n) :
    Irreducible (sectionPoly k n ε) := by
  let G := n.gcd k
  let d := n/G
  let c := k/G
  have hG : 0 < G := Nat.gcd_pos_of_pos_left k (by omega)
  have hdn : G*d=n := Nat.mul_div_cancel' (Nat.gcd_dvd_left n k)
  have hck : G*c=k := Nat.mul_div_cancel' (Nat.gcd_dvd_right n k)
  have hGk : G ≤ k := Nat.le_of_dvd hk (Nat.gcd_dvd_right n k)
  have hd2 : 2 ≤ d := by nlinarith
  have hc0 : 0 < c := by nlinarith
  have hcd : c < d := by nlinarith
  have nofactor {g : ℚ[X]} (hg : g ∣ sectionPoly k n ε)
      (ha : 0 < g.natDegree) (hhalf : 2*g.natDegree ≤ n) : False := by
    let a := g.natDegree
    have hda : d ∣ a := factor_degree hε hk (by omega) hg
    have hda' : d ≤ a := Nat.le_of_dvd ha hda
    have ha2 : 2 ≤ a := hd2.trans hda'
    obtain ⟨p,hp,hpl,hpd⟩ := hSylvester (N := n-a+1) (r := a-1)
      (by omega) (by omega)
    rw [Nat.ascFactorial_eq_prod_range] at hpd
    obtain ⟨i,hi,hpi⟩ := (hp.prime.dvd_finsetProd_iff (fun i => n-a+1+i)).mp hpd
    have hi' : i < a-1 := mem_range.mp hi
    let u := n-a+1+i
    have hu : u < n := by dsimp [u]; omega
    have hdelta : 0 < n-u ∧ n-u < a := by dsimp [u]; omega
    have hpn : ¬ p ∣ n := by
      intro hn
      have hd : p ∣ n-u := Nat.dvd_sub hn hpi
      exact (Nat.not_dvd_of_pos_of_lt hdelta.1 (by omega)) hd
    have hap : a < p := by
      by_contra! hh
      have he : p=a := by omega
      have hdp : d ∣ p := by simpa only [he] using hda
      rcases hp.eq_one_or_self_of_dvd d hdp with h | h
      · omega
      · apply hpn
        rw [←hdn,h]
        exact dvd_mul_left p G
    have hpG : ¬ p ∣ G := fun h => hpn (h.trans (Nat.gcd_dvd_left n k))
    have hpc : ¬ p ∣ c := Nat.not_dvd_of_pos_of_lt hc0 (by omega)
    have hpk : ¬ p ∣ k := by
      rw [←hck]
      intro h
      rcases hp.dvd_mul.mp h with h | h
      · exact hpG h
      · exact hpc h
    have humod : u%p=0 := Nat.mod_eq_zero_of_dvd hpi
    have hmod : n%p=n-u := by
      calc
        n%p=(u+(n-u))%p := by congr 1; omega
        _=(n-u)%p := by rw [Nat.add_mod,humod,zero_add,Nat.mod_mod]
        _=n-u := Nat.mod_eq_of_lt (by omega)
    let : Fact p.Prime := ⟨hp⟩
    have hsmall := small_factor_degree_le_mod (p := p) hε hk hpk hg hap
    rw [hmod] at hsmall
    omega
  have hf := sectionPoly_ne_zero (k := k) (n := n) hε
  have hdeg := sectionPoly_degree (k := k) (n := n) hε
  refine ⟨?_,?_⟩
  · intro hu
    have hz := natDegree_eq_zero_of_isUnit hu
    omega
  · intro g q he
    have hg0 : g ≠ 0 := fun hz => hf (by rw [he,hz,zero_mul])
    have hq0 : q ≠ 0 := fun hz => hf (by rw [he,hz,mul_zero])
    by_cases hg : g.natDegree=0
    · exact Or.inl (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hg0,hg]; simp))
    by_cases hq : q.natDegree=0
    · exact Or.inr (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hq0,hq]; simp))
    have hsum : g.natDegree+q.natDegree=n := by
      rw [←natDegree_mul hg0 hq0,←he,hdeg]
    rcases le_total g.natDegree q.natDegree with hle | hle
    · exact (nofactor ⟨q,he⟩ (by omega) (by omega)).elim
    · exact (nofactor (g := q) ⟨g,he.trans (mul_comm _ _)⟩ (by omega) (by omega)).elim

end TaylorGalois.Factorial
