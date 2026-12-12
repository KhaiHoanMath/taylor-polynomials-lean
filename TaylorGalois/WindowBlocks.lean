import TaylorGalois.WindowBlockStart
import TaylorGalois.PrimeSupplySmallBlock

/-!
# Avoiding two complementary divisors when the smaller is at most four
-/

namespace TaylorGalois.PrimeSupply
open Reciprocal

variable {a : ℤ} {b C n m r : ℕ}

theorem blocks_four (h : a.natAbs.Coprime b) (hb : 7 ≤ b)
    (hn : bound a b C ≤ n) (hm : 2 ≤ m) (h4 : m ≤ 4) (hr : n/r ≤ n.sqrt) :
    ∃ p j : ℕ, Witness a b n p j ∧ n+C<p ∧ 2≤j ∧ j+2≤n ∧ ¬m ∣ j ∧ ¬r ∣ j := by
  have hn' := hn
  unfold bound at hn'
  obtain ⟨t,ht,ht',htm,hst⟩ :
      ∃ t, 2 ≤ t ∧ t ≤ 4 ∧ t ∣ m ∧ Start a b n t := by
    by_cases hm3 : m = 3
    · exact ⟨3,by omega,by omega,by omega, start_three h hb (by omega) (by omega)⟩
    exact ⟨2,by omega,by omega,by omega, start_two h hb (by omega) (by omega)⟩
  obtain ⟨u,d,g,A,z,hu,hu',hnot,hA,hc,hd,hg,ha,hstep,hz,hzd,hbig⟩ := hst
  obtain ⟨p,j,hp,hp',hj,hj',htj,hrj⟩ := spread_small_block hb hn ht ht' hr hu hu'
    hnot hA hc hd hg ha hstep hz hzd hbig
  exact ⟨p,j,hp,hp',hj,hj',fun h => htj (dvd_trans htm h),hrj⟩

end TaylorGalois.PrimeSupply

