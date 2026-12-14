import TaylorGalois.HalfHighKernelAlgebra

/-!
# Certificates for upper prime-window kernels

A certificate bounds a signed Chebyshev and character kernel by its
desired contribution at quotient three and a finite primorial envelope.
The finite tables are checked by the kernel; the tail uses only the
pointwise bounds zero and one for the two elementary pulses.
-/

namespace TaylorGalois.Primes.HalfHigh
open Nat Finset Bias

structure KernelData where
  modulus : ℕ
  classed : Bool
  denominator : ℕ
  chebyshev : Weights
  character : Weights
  errors : List (ℕ × ℕ)
  cutoff : ℕ

def envelope (e : List (ℕ × ℕ)) (t : ℕ) : ℕ :=
  (e.map (fun v => if v.1 ≤ t then v.2 else 0)).sum

def chebKernel (w : Weights) (t : ℕ) : ℤ :=
  linear w (fun j => High.slope (t/j))

def charKernel (d : ℕ) (w : Weights) (t : ℕ) : ℤ :=
  linear w (fun j => pulse d (t/j))

def KernelData.GoodAt (A : KernelData) (t : ℕ) : Prop :=
  chebKernel A.chebyshev t + charKernel A.modulus A.character t ≤
    (if t = 3 then (A.denominator:ℤ) else 0) + envelope A.errors t ∧
  chebKernel A.chebyshev t - charKernel A.modulus A.character t ≤
    (if t = 3 ∧ A.classed = false then (A.denominator:ℤ) else 0) + envelope A.errors t

instance (A : KernelData) (t : ℕ) : Decidable (A.GoodAt t) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem envelope_entry {e : List (ℕ × ℕ)} {j b t : ℕ}
    (h : (j,b) ∈ e) (hj : j ≤ t) : b ≤ envelope e t := by
  have hm : b ∈ e.map (fun v => if v.1 ≤ t then v.2 else 0) :=
    List.mem_map.mpr ⟨(j,b),h,by simp [hj]⟩
  exact List.single_le_sum (fun _ _ => Nat.zero_le _) b hm

theorem envelope_mono (e : List (ℕ × ℕ)) {s t : ℕ} (h : s ≤ t) :
    envelope e s ≤ envelope e t := by
  induction e with
  | nil => simp [envelope]
  | cons v e ih =>
    simp only [envelope,List.map_cons,List.sum_cons] at ih ⊢
    split_ifs <;> omega

theorem kernel_tail (A : KernelData) {B : ℕ}
    (hc : 3 < A.cutoff) (he : B ≤ envelope A.errors A.cutoff)
    (hB : positive A.chebyshev + max (positive A.character) (negative A.character) ≤ B)
    {t : ℕ} (ht : A.cutoff ≤ t) : A.GoodAt t := by
  have hL := linear_le_positive A.chebyshev (fun j => High.slope (t/j))
    (fun j => (High.slope_control _).1)
  have hpulse (j : ℕ) : 0 ≤ pulse A.modulus (t/j) ∧ pulse A.modulus (t/j) ≤ 1 := by
    unfold pulse
    split <;> simp
  have hP := linear_le_positive A.character (fun j => pulse A.modulus (t/j)) hpulse
  have hM := negative_le_linear A.character (fun j => pulse A.modulus (t/j)) hpulse
  have hE := he.trans (envelope_mono A.errors ht)
  have hpos := Nat.le_max_left (positive A.character) (negative A.character)
  have hneg := Nat.le_max_right (positive A.character) (negative A.character)
  have hB' : (positive A.chebyshev:ℤ) + max (positive A.character:ℤ) (negative A.character:ℤ) ≤ B := by
    exact_mod_cast hB
  have hE' : (B:ℤ) ≤ envelope A.errors t := by exact_mod_cast hE
  have hp' : (positive A.character:ℤ) ≤ max (positive A.character:ℤ) (negative A.character:ℤ) := by
    exact_mod_cast hpos
  have hm' : (negative A.character:ℤ) ≤ max (positive A.character:ℤ) (negative A.character:ℤ) := by
    exact_mod_cast hneg
  unfold KernelData.GoodAt chebKernel charKernel
  have ht3 : t ≠ 3 := by omega
  simp only [ht3,false_and,↓reduceIte,zero_add]
  constructor <;> linarith

theorem finite_grid {A : KernelData} {block count : ℕ} (hb : 0 < block)
    (h : ∀ k : Fin count, ∀ i : Fin block, A.GoodAt (block*k.val+i.val)) :
    ∀ t < block*count, A.GoodAt t := by
  intro t ht
  have hk : t/block < count := (Nat.div_lt_iff_lt_mul hb).mpr (by simpa [Nat.mul_comm] using ht)
  have hi : t%block < block := Nat.mod_lt _ hb
  have hh := h ⟨t/block,hk⟩ ⟨t%block,hi⟩
  have he := Nat.mod_add_div t block
  simpa only [show block*(t/block)+t%block=t by omega] using hh

theorem kernel_all (A : KernelData) {B : ℕ}
    (hc : 3 < A.cutoff) (he : B ≤ envelope A.errors A.cutoff)
    (hB : positive A.chebyshev + max (positive A.character) (negative A.character) ≤ B)
    (hsmall : ∀ t < A.cutoff, A.GoodAt t) : ∀ t, A.GoodAt t := by
  intro t
  by_cases h : t < A.cutoff
  · exact hsmall t h
  · exact kernel_tail A hc he hB (by omega)

end TaylorGalois.Primes.HalfHigh
