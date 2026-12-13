import TaylorGalois.TailMinkowskiSurplus

/-!
# A local different budget with one large tame factor

If one residue-degree-one factor accounts for all but `k-1` local
degrees, the other local different exponents cost only a bounded
additive error. The estimate retains that error explicitly.
-/

noncomputable section
namespace TaylorGalois.Tail
open Finset
open scoped Classical

theorem different_sum_of_large_tame_factor (p : ℕ) {ι : Type*} (T : Finset ι)
    (e f d : ι → ℕ) (P : ι) {n k : ℕ}
    (hP : P ∈ T) (hk : 1 ≤ k) (hlarge : e P+k=n+1) (hres : f P=1)
    (hpos : ∀ Q ∈ T, 0 < f Q)
    (hdegree : ∑ Q ∈ T, e Q*f Q=n)
    (htame : d P ≤ e P-1)
    (hdiff : ∀ Q ∈ T, Q ≠ P → d Q ≤ e Q+e Q*padicValNat p (e Q)-1) :
    ∑ Q ∈ T, d Q*f Q ≤ n+k^2 := by
  have hsmall : ∑ Q ∈ T.erase P, e Q*f Q=k-1 := by
    have h := Finset.sum_erase_add T (fun Q => e Q*f Q) hP
    rw [hdegree, hres, mul_one] at h
    omega
  have hbound (Q : ι) (hQ : Q ∈ T.erase P) : d Q*f Q ≤ k*(e Q*f Q) := by
    have hQT := (Finset.mem_erase.mp hQ).2
    have hne := (Finset.mem_erase.mp hQ).1
    have heQ : e Q ≤ k-1 := by
      have hle : e Q*f Q ≤ ∑ R ∈ T.erase P, e R*f R :=
        Finset.single_le_sum (fun R _ => Nat.zero_le (e R*f R)) hQ
      rw [hsmall] at hle
      exact (Nat.le_mul_of_pos_right _ (hpos Q hQT)).trans hle
    have hv : padicValNat p (e Q) ≤ k-1 :=
      ((padicValNat_le_nat_log (e Q)).trans (Nat.log_le_self _ _)).trans heQ
    have hd := hdiff Q hQT hne
    have hd' : d Q ≤ k*e Q := by
      have hsub := Nat.sub_le (e Q+e Q*padicValNat p (e Q)) 1
      have hmul := Nat.mul_le_mul_left (e Q) hv
      have hk' : k-1+1=k := by omega
      nlinarith
    simpa only [mul_assoc] using Nat.mul_le_mul_right (f Q) hd'
  have hs : ∑ Q ∈ T.erase P, d Q*f Q ≤ k*(k-1) := by
    calc
      _ ≤ ∑ Q ∈ T.erase P, k*(e Q*f Q) := Finset.sum_le_sum hbound
      _ = _ := by rw [← Finset.mul_sum, hsmall]
  have he : d P ≤ n := (htame.trans (Nat.sub_le _ _)).trans (by omega)
  rw [← Finset.sum_erase_add T (fun Q => d Q*f Q) hP, hres, mul_one]
  have hk' : k*(k-1) ≤ k*k := Nat.mul_le_mul_left k (Nat.sub_le _ _)
  nlinarith

end TaylorGalois.Tail
