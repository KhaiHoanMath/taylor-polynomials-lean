import Mathlib.Data.Nat.Factorial.BigOperators
import TaylorGalois.FactorialPrimeCheck
import Mathlib.Tactic.Convert

/-!
# Kernel checker for factorial-block large-prime-part certificates

An interval certificate contains pairwise coprime prime powers whose
product exceeds half the endpoint. Every power divides a term of the
block at the left endpoint, and its base prime exceeds the interval's
right endpoint. Thus it excludes every block length in that interval.
-/

namespace TaylorGalois.Factorial.PrimePartCertificate
open Finset

abbrev Power := ℕ × ℕ
abbrev Interval := ℕ × List Power

def value (w : Power) : ℕ := w.1^w.2

def product (ws : List Power) : ℕ := (ws.map value).prod

def powersCheck (N lo hi : ℕ) : List Power → Bool
  | [] => true
  | (p,r)::ws => (primeCheck p && decide (hi < p ∧ N%(p^r) < lo ∧
      Nat.Coprime (p^r) (product ws))) && powersCheck N lo hi ws

theorem power_dvd_block_of_mod {N k q : ℕ} (h : N%q < k) : q ∣ N.descFactorial k := by
  have hterm : N-N%q ∣ N.descFactorial k := by
    rw [Nat.descFactorial_eq_prod_range]
    exact dvd_prod_of_mem (fun j => N-j) (mem_range.mpr h)
  apply dvd_trans _ hterm
  refine ⟨N/q,?_⟩
  have H := Nat.mod_add_div N q
  omega

theorem powersCheck_sound {N lo hi : ℕ} {ws : List Power}
    (h : powersCheck N lo hi ws=true) {k A : ℕ} (hlo : lo ≤ k) (hhi : k ≤ hi)
    (hlarge : ∀ p r, p.Prime → k < p → p^r ∣ N.descFactorial k → p^r ∣ A) :
    product ws ∣ A := by
  induction ws with
  | nil => simp [product]
  | cons w ws ih =>
    rcases w with ⟨p,r⟩
    simp only [powersCheck,Bool.and_eq_true,decide_eq_true_eq] at h
    have hd : p^r ∣ A := hlarge p r (primeCheck_sound h.1.1) (hhi.trans_lt h.1.2.1)
      (power_dvd_block_of_mod (h.1.2.2.1.trans_le hlo))
    have htail := ih h.2
    have H := h.1.2.2.2.mul_dvd_of_dvd_of_dvd hd htail
    simpa only [product,List.map_cons,List.prod_cons,value] using H

def rowCheck (N lo hi : ℕ) : List Interval → Bool
  | [] => decide (hi < lo)
  | (u,ws)::rest => decide (lo ≤ u ∧ N < 2*product ws) &&
      (powersCheck N lo u ws && rowCheck N (u+1) hi rest)

theorem rowCheck_sound {N lo hi : ℕ} {row : List Interval}
    (h : rowCheck N lo hi row=true) {k A : ℕ} (hlo : lo ≤ k) (hhi : k ≤ hi)
    (hA : 0 < A) (hAN : 2*A ≤ N)
    (hlarge : ∀ p r, p.Prime → k < p → p^r ∣ N.descFactorial k → p^r ∣ A) : False := by
  induction row generalizing lo with
  | nil => simp only [rowCheck,decide_eq_true_eq] at h; omega
  | cons w rest ih =>
    rcases w with ⟨u,ws⟩
    simp only [rowCheck,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases hku : k ≤ u
    · have hd := powersCheck_sound h.2.1 hlo hku hlarge
      have hle := Nat.le_of_dvd hA hd
      omega
    · exact ih h.2.2 (by omega)

def rowsCheck (start : ℕ) : List (List Interval) → Bool
  | [] => true
  | row::rest => rowCheck start 4 (min 299 (start/4)) row && rowsCheck (start+1) rest

theorem rowsCheck_sound {start : ℕ} {rows : List (List Interval)}
    (h : rowsCheck start rows=true) {N k A : ℕ} (hl : start ≤ N)
    (hu : N < start+rows.length) (hk4 : 4 ≤ k) (hk300 : k < 300) (hkN : 4*k ≤ N)
    (hA : 0 < A) (hAN : 2*A ≤ N)
    (hlarge : ∀ p r, p.Prime → k < p → p^r ∣ N.descFactorial k → p^r ∣ A) : False := by
  induction rows generalizing start with
  | nil => simp only [List.length_nil,add_zero] at hu; omega
  | cons row rows ih =>
    simp only [rowsCheck,Bool.and_eq_true] at h
    by_cases he : N=start
    · subst N
      exact rowCheck_sound h.1 hk4 (by omega) hA hAN hlarge
    · apply ih h.2 (by omega)
      simp only [List.length_cons] at hu
      omega

end TaylorGalois.Factorial.PrimePartCertificate
