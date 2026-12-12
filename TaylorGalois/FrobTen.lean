import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Ring

/-!
# The reversal of the tenth central-binomial section modulo 29

The certificates are additions and multiplications of coefficient lists in
ascending order. Every modular product checks both quotient and remainder.
The computations use the kernel's reduction of finite field arithmetic.
-/

namespace TaylorGalois

open Polynomial

local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

noncomputable abbrev revTen : (ZMod 29)[X] :=
  ∑ j ∈ Finset.range 11, C (j.centralBinom : ZMod 29) * X^(10-j)

namespace Ten

private abbrev Coeffs := List (ZMod 29)

private noncomputable def poly : Coeffs → (ZMod 29)[X]
  | [] => 0
  | a :: l => C a + X * poly l

private def plus : Coeffs → Coeffs → Coeffs
  | [], v => v
  | u, [] => u
  | a :: u, b :: v => (a+b) :: plus u v

private def prod : Coeffs → Coeffs → Coeffs
  | [], _ => []
  | a :: u, v => plus (v.map (a * ·)) (0 :: prod u v)

private theorem poly_plus (u v : Coeffs) : poly (plus u v) = poly u + poly v := by
  induction u generalizing v with
  | nil => simp [plus,poly]
  | cons a u ih =>
    cases v with
    | nil => simp [plus,poly]
    | cons b v => rw [plus,poly,poly,poly,ih,map_add]; ring

private theorem poly_map (a : ZMod 29) (v : Coeffs) :
    poly (v.map (a * ·)) = C a * poly v := by
  induction v with
  | nil => simp [poly]
  | cons b v ih => rw [List.map_cons,poly,poly,ih,map_mul]; ring

private theorem poly_prod (u v : Coeffs) : poly (prod u v) = poly u * poly v := by
  induction u with
  | nil => simp [prod,poly]
  | cons a u ih => rw [prod,poly_plus,poly_map,poly,poly,ih,map_zero]; ring

private def row : Coeffs := [26,16,23,10,25,20,12,20,6,2,1]
private def xList : Coeffs := [0,1,0,0,0,0,0,0,0,0]

private theorem row_eq : poly row = revTen := by
  have h : row = ([10,9,8,7,6,5,4,3,2,1,0] : List ℕ).map
      (fun j => (j.centralBinom : ZMod 29)) := by decide +kernel
  rw [h]
  simp only [List.map_cons, List.map_nil, poly, revTen, Finset.sum_range_succ,
    Finset.sum_range_zero]
  ring

private theorem xList_eq : poly xList = X := by simp [xList, poly]

private def Rep (m : ℕ) (a : Coeffs) : Prop := revTen ∣ X^m - poly a

private theorem step {m n k : ℕ} {a b : Coeffs}
    (ha : Rep m a) (hb : Rep n b) (hk : m+n = k)
    (q r : Coeffs) (h : prod a b = plus (prod row q) r) :
    Rep k r := by
  rw [← hk]
  unfold Rep at *
  have he := congrArg poly h
  rw [poly_prod,poly_plus,poly_prod,row_eq] at he
  have hm := dvd_mul_sub_mul ha hb
  rw [he] at hm
  convert dvd_add hm (dvd_mul_right revTen (poly q)) using 1
  rw [pow_add]
  ring

private theorem start : Rep 1 xList := by simp [Rep, xList_eq]

private theorem card_degree : revTen.natDegree = 10 := by
  rw [← row_eq]
  simp only [row, poly, mul_zero, add_zero, map_one]
  compute_degree!

set_option maxHeartbeats 1200000 in
private theorem cert2 : Rep (29^2 : ℕ) [1,9,15,12,23,6,5,20,19,9] := by
  rw [show (29^2 : ℕ) = 841 by decide]
  have h2 : Rep 2 [0,0,1,0,0,0,0,0,0,0] :=
    step start start rfl [0,0,0,0,0,0,0,0,0] _ (by decide +kernel)
  have h3 : Rep 3 [0,0,0,1,0,0,0,0,0,0] :=
    step h2 start rfl [0,0,0,0,0,0,0,0,0] _ (by decide +kernel)
  have h6 : Rep 6 [0,0,0,0,0,0,1,0,0,0] :=
    step h3 h3 rfl [0,0,0,0,0,0,0,0,0] _ (by decide +kernel)
  have h12 : Rep 12 [23,26,23,21,18,22,10,15,11,25] :=
    step h6 h6 rfl [27,27,1,0,0,0,0,0,0] _ (by decide +kernel)
  have h13 : Rep 13 [17,0,2,5,5,11,12,3,10,19] :=
    step h12 start rfl [25,0,0,0,0,0,0,0,0] _ (by decide +kernel)
  have h26 : Rep 26 [0,5,15,25,20,0,0,0,0,0] :=
    step h13 h13 rfl [10,26,14,27,22,1,8,6,13] _ (by decide +kernel)
  have h52 : Rep 52 [0,0,25,5,11,22,7,14,23,0] :=
    step h26 h26 rfl [0,0,0,0,0,0,0,0,0] _ (by decide +kernel)
  have h104 : Rep 104 [6,11,14,8,7,16,8,11,19,18] :=
    step h52 h52 rfl [2,24,3,16,28,21,7,0,0] _ (by decide +kernel)
  have h105 : Rep 105 [25,8,3,8,22,24,3,25,19,12] :=
    step h104 start rfl [18,0,0,0,0,0,0,0,0] _ (by decide +kernel)
  have h210 : Rep 210 [22,10,5,13,20,20,9,18,18,9] :=
    step h105 h105 rfl [2,16,2,24,1,19,22,23,28] _ (by decide +kernel)
  have h420 : Rep 420 [4,21,13,7,0,18,10,2,28,16] :=
    step h210 h210 rfl [14,22,16,21,17,21,12,17,23] _ (by decide +kernel)
  have h840 : Rep 840 [24,13,25,12,3,9,17,21,0,10] :=
    step h420 h420 rfl [22,27,4,18,5,9,23,7,24] _ (by decide +kernel)
  have h841 : Rep 841 [1,9,15,12,23,6,5,20,19,9] :=
    step h840 start rfl [10,0,0,0,0,0,0,0,0] _ (by decide +kernel)
  exact h841

set_option maxHeartbeats 1200000 in
private theorem cert14 : Rep (29^14 : ℕ) [0,1,0,0,0,0,0,0,0,0] := by
  rw [show (29^14 : ℕ) = 297558232675799463481 by decide]
  have h2 : Rep 2 [0,0,1,0,0,0,0,0,0,0] :=
    step start start rfl [0,0,0,0,0,0,0,0,0] _ (by decide +kernel)
  have h4 : Rep 4 [0,0,0,0,1,0,0,0,0,0] :=
    step h2 h2 rfl [0,0,0,0,0,0,0,0,0] _ (by decide +kernel)
  have h8 : Rep 8 [0,0,0,0,0,0,0,0,1,0] :=
    step h4 h4 rfl [0,0,0,0,0,0,0,0,0] _ (by decide +kernel)
  have h16 : Rep 16 [9,13,1,8,0,17,25,17,6,26] :=
    step h8 h8 rfl [3,1,19,25,27,27,1,0,0] _ (by decide +kernel)
  have h32 : Rep 32 [2,28,4,3,22,6,21,11,11,14] :=
    step h16 h16 rfl [22,10,16,25,14,19,17,4,9] _ (by decide +kernel)
  have h64 : Rep 64 [13,3,15,21,16,22,27,14,11,8] :=
    step h32 h32 rfl [3,28,17,2,0,22,1,3,22] _ (by decide +kernel)
  have h128 : Rep 128 [26,22,24,5,25,4,22,4,17,16] :=
    step h64 h64 rfl [20,1,24,21,6,22,10,19,6] _ (by decide +kernel)
  have h129 : Rep 129 [19,2,2,9,11,24,15,21,24,14] :=
    step h128 start rfl [16,0,0,0,0,0,0,0,0] _ (by decide +kernel)
  have h258 : Rep 258 [20,8,0,0,20,7,27,0,12,13] :=
    step h129 h129 rfl [12,22,28,19,5,17,8,19,22] _ (by decide +kernel)
  have h516 : Rep 516 [21,9,21,17,28,4,19,0,3,14] :=
    step h258 h258 rfl [9,12,22,13,28,13,23,3,24] _ (by decide +kernel)
  have h1032 : Rep 1032 [24,1,26,2,1,8,7,9,17,8] :=
    step h516 h516 rfl [6,3,1,4,9,26,0,11,22] _ (by decide +kernel)
  have h2064 : Rep 2064 [2,23,18,13,6,25,25,6,4,0] :=
    step h1032 h1032 rfl [2,12,17,9,4,28,22,28,6] _ (by decide +kernel)
  have h4128 : Rep 4128 [12,4,20,24,7,8,26,7,11,16] :=
    step h2064 h2064 rfl [22,1,19,13,21,16,16,0,0] _ (by decide +kernel)
  have h4129 : Rep 4129 [19,17,13,5,1,6,19,25,27,8] :=
    step h4128 start rfl [16,0,0,0,0,0,0,0,0] _ (by decide +kernel)
  have h8258 : Rep 8258 [19,2,2,20,18,15,14,15,2,28] :=
    step h4129 h4129 rfl [2,28,1,13,19,16,21,14,6] _ (by decide +kernel)
  have h16516 : Rep 16516 [2,4,14,0,0,26,20,1,0,10] :=
    step h8258 h8258 rfl [6,8,28,23,13,1,9,23,1] _ (by decide +kernel)
  have h16517 : Rep 16517 [1,16,6,1,11,3,22,23,28,9] :=
    step h16516 start rfl [10,0,0,0,0,0,0,0,0] _ (by decide +kernel)
  have h33034 : Rep 33034 [26,8,25,25,24,27,13,14,3,1] :=
    step h16517 h16517 rfl [18,1,14,28,11,15,28,23,23] _ (by decide +kernel)
  have h33035 : Rep 33035 [3,10,14,15,0,4,15,22,8,1] :=
    step h33034 start rfl [1,0,0,0,0,0,0,0,0] _ (by decide +kernel)
  have h66070 : Rep 66070 [15,26,9,13,25,3,0,23,1,22] :=
    step h33035 h33035 rfl [2,9,5,22,26,14,16,14,1] _ (by decide +kernel)
  have h66071 : Rep 66071 [8,11,13,21,14,20,0,24,7,15] :=
    step h66070 start rfl [22,0,0,0,0,0,0,0,0] _ (by decide +kernel)
  have h132142 : Rep 132142 [3,7,13,4,20,5,12,7,7,22] :=
    step h66071 h66071 rfl [28,6,6,4,23,1,15,21,22] _ (by decide +kernel)
  have h264284 : Rep 264284 [24,0,2,23,4,19,24,27,1,1] :=
    step h132142 h132142 rfl [5,3,3,14,26,28,20,7,20] _ (by decide +kernel)
  have h528568 : Rep 528568 [13,1,15,22,18,8,14,21,20,11] :=
    step h264284 h264284 rfl [25,8,14,23,19,13,20,0,1] _ (by decide +kernel)
  have h528569 : Rep 528569 [4,11,9,21,8,1,21,26,13,27] :=
    step h528568 start rfl [11,0,0,0,0,0,0,0,0] _ (by decide +kernel)
  have h1057138 : Rep 1057138 [7,12,28,11,16,18,21,20,7,27] :=
    step h528569 h528569 rfl [26,7,27,21,14,28,16,27,4] _ (by decide +kernel)
  have h1057139 : Rep 1057139 [23,10,0,19,3,27,13,3,3,11] :=
    step h1057138 start rfl [27,0,0,0,0,0,0,0,0] _ (by decide +kernel)
  have h2114278 : Rep 2114278 [11,14,15,21,6,5,26,14,3,0] :=
    step h1057139 h1057139 rfl [11,26,11,20,15,2,20,27,5] _ (by decide +kernel)
  have h4228556 : Rep 4228556 [28,9,10,16,13,28,20,18,4,26] :=
    step h2114278 h2114278 rfl [27,25,4,24,21,8,9,0,0] _ (by decide +kernel)
  have h8457112 : Rep 8457112 [27,22,28,27,26,26,2,25,28,2] :=
    step h4228556 h4228556 rfl [28,8,24,20,23,17,25,16,9] _ (by decide +kernel)
  have h8457113 : Rep 8457113 [6,24,5,8,6,15,2,20,13,24] :=
    step h8457112 start rfl [2,0,0,0,0,0,0,0,0] _ (by decide +kernel)
  have h16914226 : Rep 16914226 [20,16,5,2,15,20,11,28,11,8] :=
    step h8457113 h8457113 rfl [14,13,5,23,11,26,5,23,25] _ (by decide +kernel)
  have h16914227 : Rep 16914227 [24,8,6,12,5,0,11,25,9,24] :=
    step h16914226 start rfl [8,0,0,0,0,0,0,0,0] _ (by decide +kernel)
  have h33828454 : Rep 33828454 [23,16,4,6,18,22,0,4,1,16] :=
    step h16914227 h16914227 rfl [9,22,22,7,11,4,19,5,25] _ (by decide +kernel)
  have h67656908 : Rep 67656908 [2,3,9,20,13,24,1,11,10,26] :=
    step h33828454 h33828454 rfl [8,11,15,5,20,25,17,13,24] _ (by decide +kernel)
  have h67656909 : Rep 67656909 [20,21,14,10,8,15,2,3,0,16] :=
    step h67656908 start rfl [26,0,0,0,0,0,0,0,0] _ (by decide +kernel)
  have h135313818 : Rep 135313818 [25,8,10,0,26,25,25,26,24,6] :=
    step h67656909 h67656909 rfl [20,13,18,20,16,8,19,10,24] _ (by decide +kernel)
  have h270627636 : Rep 270627636 [1,4,19,19,10,0,12,7,26,28] :=
    step h135313818 h135313818 rfl [24,25,10,17,26,9,8,13,7] _ (by decide +kernel)
  have h541255272 : Rep 541255272 [8,3,27,10,8,9,16,1,3,21] :=
    step h270627636 h270627636 rfl [12,14,3,26,27,15,10,4,1] _ (by decide +kernel)
  have h1082510544 : Rep 1082510544 [23,17,8,24,0,6,0,4,20,2] :=
    step h541255272 h541255272 rfl [25,7,17,22,19,10,19,27,6] _ (by decide +kernel)
  have h2165021088 : Rep 2165021088 [1,23,9,17,22,10,16,9,14,24] :=
    step h1082510544 h1082510544 rfl [27,7,9,19,7,22,16,14,4] _ (by decide +kernel)
  have h4330042176 : Rep 4330042176 [22,9,16,13,23,23,17,11,17,16] :=
    step h2165021088 h2165021088 rfl [7,25,10,17,24,2,17,13,25] _ (by decide +kernel)
  have h4330042177 : Rep 4330042177 [19,27,18,1,19,22,5,16,2,14] :=
    step h4330042176 start rfl [16,0,0,0,0,0,0,0,0] _ (by decide +kernel)
  have h8660084354 : Rep 8660084354 [5,5,6,1,3,20,28,10,13,27] :=
    step h4330042177 h4330042177 rfl [7,16,18,12,6,28,6,12,22] _ (by decide +kernel)
  have h17320168708 : Rep 17320168708 [19,6,12,0,2,4,13,21,23,15] :=
    step h8660084354 h8660084354 rfl [27,23,25,9,14,7,22,27,4] _ (by decide +kernel)
  have h17320168709 : Rep 17320168709 [16,11,9,7,2,21,27,3,18,22] :=
    step h17320168708 start rfl [15,0,0,0,0,0,0,0,0] _ (by decide +kernel)
  have h34640337418 : Rep 34640337418 [15,15,7,17,28,21,12,13,25,5] :=
    step h17320168709 h17320168709 rfl [26,7,6,18,21,25,21,27,20] _ (by decide +kernel)
  have h34640337419 : Rep 34640337419 [15,22,16,15,8,15,19,28,12,15] :=
    step h34640337418 start rfl [5,0,0,0,0,0,0,0,0] _ (by decide +kernel)
  have h69280674838 : Rep 69280674838 [8,5,18,19,18,0,6,9,13,8] :=
    step h34640337419 h34640337419 rfl [5,21,9,2,15,3,17,26,22] _ (by decide +kernel)
  have h138561349676 : Rep 138561349676 [22,12,17,4,10,3,25,21,14,19] :=
    step h69280674838 h69280674838 rfl [15,9,16,25,2,18,1,22,6] _ (by decide +kernel)
  have h277122699352 : Rep 277122699352 [14,7,7,6,13,4,23,11,23,24] :=
    step h138561349676 h138561349676 rfl [27,9,18,14,23,0,20,13,13] _ (by decide +kernel)
  have h277122699353 : Rep 277122699353 [14,7,6,28,15,26,6,7,12,4] :=
    step h277122699352 start rfl [24,0,0,0,0,0,0,0,0] _ (by decide +kernel)
  have h554245398706 : Rep 554245398706 [1,10,9,9,14,15,3,6,25,16] :=
    step h277122699353 h277122699353 rfl [22,7,11,25,11,24,5,6,16] _ (by decide +kernel)
  have h554245398707 : Rep 554245398707 [19,6,19,23,15,13,26,2,26,22] :=
    step h554245398706 start rfl [16,0,0,0,0,0,0,0,0] _ (by decide +kernel)
  have h1108490797414 : Rep 1108490797414 [7,1,10,10,20,6,14,28,0,7] :=
    step h554245398707 h554245398707 rfl [27,20,16,13,1,20,2,2,20] _ (by decide +kernel)
  have h2216981594828 : Rep 2216981594828 [23,26,28,6,20,27,18,10,9,3] :=
    step h1108490797414 h1108490797414 rfl [1,19,23,27,14,28,4,18,20] _ (by decide +kernel)
  have h2216981594829 : Rep 2216981594829 [9,4,15,27,18,18,20,16,21,3] :=
    step h2216981594828 start rfl [3,0,0,0,0,0,0,0,0] _ (by decide +kernel)
  have h4433963189658 : Rep 4433963189658 [11,20,8,19,13,19,24,6,10,26] :=
    step h2216981594829 h2216981594829 rfl [25,0,12,0,11,10,6,21,9] _ (by decide +kernel)
  have h8867926379316 : Rep 8867926379316 [22,8,27,23,12,6,1,20,25,6] :=
    step h4433963189658 h4433963189658 rfl [25,28,13,13,8,19,21,9,9] _ (by decide +kernel)
  have h8867926379317 : Rep 8867926379317 [18,13,15,25,18,8,21,26,13,13] :=
    step h8867926379316 start rfl [6,0,0,0,0,0,0,0,0] _ (by decide +kernel)
  have h17735852758634 : Rep 17735852758634 [14,7,28,6,15,9,11,11,11,5] :=
    step h8867926379317 h8867926379317 rfl [3,17,22,23,25,7,5,0,24] _ (by decide +kernel)
  have h35471705517268 : Rep 35471705517268 [28,24,18,18,3,3,17,23,21,16] :=
    step h17735852758634 h17735852758634 rfl [2,21,20,26,18,5,19,2,25] _ (by decide +kernel)
  have h70943411034536 : Rep 70943411034536 [3,10,24,18,17,24,8,2,10,15] :=
    step h35471705517268 h35471705517268 rfl [20,10,25,26,26,7,17,15,24] _ (by decide +kernel)
  have h141886822069072 : Rep 141886822069072 [14,21,25,8,6,12,2,14,12,0] :=
    step h70943411034536 h70943411034536 rfl [21,12,7,6,5,26,9,24,22] _ (by decide +kernel)
  have h283773644138144 : Rep 283773644138144 [15,4,19,10,26,18,11,10,6,27] :=
    step h141886822069072 h141886822069072 rfl [17,12,4,0,9,19,28,0,0] _ (by decide +kernel)
  have h567547288276288 : Rep 567547288276288 [23,15,11,2,5,23,21,18,6,5] :=
    step h283773644138144 h283773644138144 rfl [10,28,15,4,14,0,7,26,4] _ (by decide +kernel)
  have h567547288276289 : Rep 567547288276289 [15,1,16,19,22,21,21,8,17,25] :=
    step h567547288276288 start rfl [5,0,0,0,0,0,0,0,0] _ (by decide +kernel)
  have h1135094576552578 : Rep 1135094576552578 [8,21,0,9,22,16,28,20,20,26] :=
    step h567547288276289 h567547288276289 rfl [5,14,1,9,17,7,1,6,16] _ (by decide +kernel)
  have h1135094576552579 : Rep 1135094576552579 [20,27,3,1,26,24,23,1,9,26] :=
    step h1135094576552578 start rfl [26,0,0,0,0,0,0,0,0] _ (by decide +kernel)
  have h2270189153105158 : Rep 2270189153105158 [6,7,2,23,0,24,25,9,7,21] :=
    step h1135094576552579 h1135094576552579 rfl [4,2,20,8,23,5,20,15,9] _ (by decide +kernel)
  have h2270189153105159 : Rep 2270189153105159 [5,18,17,24,20,15,4,11,28,23] :=
    step h2270189153105158 start rfl [21,0,0,0,0,0,0,0,0] _ (by decide +kernel)
  have h4540378306210318 : Rep 4540378306210318 [20,21,0,11,4,3,16,17,8,24] :=
    step h2270189153105159 h2270189153105159 rfl [8,9,22,10,14,24,5,27,7] _ (by decide +kernel)
  have h9080756612420636 : Rep 9080756612420636 [10,18,19,23,15,16,2,5,13,2] :=
    step h4540378306210318 h4540378306210318 rfl [15,9,3,25,22,7,4,15,25] _ (by decide +kernel)
  have h9080756612420637 : Rep 9080756612420637 [6,7,1,28,2,4,21,20,22,9] :=
    step h9080756612420636 start rfl [2,0,0,0,0,0,0,0,0] _ (by decide +kernel)
  have h18161513224841274 : Rep 18161513224841274 [16,22,10,17,17,23,26,19,6,26] :=
    step h9080756612420637 h9080756612420637 rfl [3,5,23,2,18,20,6,2,23] _ (by decide +kernel)
  have h18161513224841275 : Rep 18161513224841275 [20,6,4,11,5,19,1,28,8,12] :=
    step h18161513224841274 start rfl [26,0,0,0,0,0,0,0,0] _ (by decide +kernel)
  have h36323026449682550 : Rep 36323026449682550 [9,22,18,21,3,25,10,3,2,0] :=
    step h18161513224841275 h18161513224841275 rfl [5,12,14,18,25,12,6,20,28] _ (by decide +kernel)
  have h36323026449682551 : Rep 36323026449682551 [0,9,22,18,21,3,25,10,3,2] :=
    step h36323026449682550 start rfl [0,0,0,0,0,0,0,0,0] _ (by decide +kernel)
  have h72646052899365102 : Rep 72646052899365102 [25,20,11,23,1,23,11,2,2,22] :=
    step h36323026449682551 h36323026449682551 rfl [18,6,21,26,17,22,17,4,4] _ (by decide +kernel)
  have h72646052899365103 : Rep 72646052899365103 [8,21,7,23,24,25,20,6,15,16] :=
    step h72646052899365102 start rfl [22,0,0,0,0,0,0,0,0] _ (by decide +kernel)
  have h145292105798730206 : Rep 145292105798730206 [12,19,15,19,13,23,25,19,27,25] :=
    step h72646052899365103 h72646052899365103 rfl [2,21,6,24,21,3,18,26,24] _ (by decide +kernel)
  have h290584211597460412 : Rep 290584211597460412 [27,13,19,8,1,22,12,24,28,7] :=
    step h145292105798730206 h145292105798730206 rfl [19,2,19,5,5,11,20,13,16] _ (by decide +kernel)
  have h290584211597460413 : Rep 290584211597460413 [21,2,26,7,7,6,25,17,11,14] :=
    step h290584211597460412 start rfl [7,0,0,0,0,0,0,0,0] _ (by decide +kernel)
  have h581168423194920826 : Rep 581168423194920826 [27,2,9,15,11,4,12,20,5,0] :=
    step h290584211597460413 h290584211597460413 rfl [7,10,25,9,12,17,24,3,22] _ (by decide +kernel)
  have h581168423194920827 : Rep 581168423194920827 [0,27,2,9,15,11,4,12,20,5] :=
    step h581168423194920826 start rfl [0,0,0,0,0,0,0,0,0] _ (by decide +kernel)
  have h1162336846389841654 : Rep 1162336846389841654 [14,19,22,27,5,17,5,15,27,5] :=
    step h581168423194920827 h581168423194920827 rfl [24,28,1,12,10,24,12,5,25] _ (by decide +kernel)
  have h2324673692779683308 : Rep 2324673692779683308 [24,12,3,14,1,17,8,21,19,13] :=
    step h1162336846389841654 h1162336846389841654 rfl [20,1,8,26,4,28,28,17,25] _ (by decide +kernel)
  have h4649347385559366616 : Rep 4649347385559366616 [0,15,8,1,27,12,6,22,19,4] :=
    step h2324673692779683308 h2324673692779683308 rfl [11,7,9,26,17,22,16,11,24] _ (by decide +kernel)
  have h9298694771118733232 : Rep 9298694771118733232 [4,27,26,15,4,24,19,17,5,19] :=
    step h4649347385559366616 h4649347385559366616 rfl [11,0,18,19,11,22,27,4,16] _ (by decide +kernel)
  have h9298694771118733233 : Rep 9298694771118733233 [28,19,25,10,4,1,28,16,19,25] :=
    step h9298694771118733232 start rfl [19,0,0,0,0,0,0,0,0] _ (by decide +kernel)
  have h18597389542237466466 : Rep 18597389542237466466 [15,17,21,12,2,28,17,23,18,4] :=
    step h9298694771118733233 h9298694771118733233 rfl [24,11,1,28,4,13,12,19,16] _ (by decide +kernel)
  have h18597389542237466467 : Rep 18597389542237466467 [12,9,12,10,28,9,9,24,28,10] :=
    step h18597389542237466466 start rfl [4,0,0,0,0,0,0,0,0] _ (by decide +kernel)
  have h37194779084474932934 : Rep 37194779084474932934 [1,3,1,6,4,12,21,0,5,11] :=
    step h18597389542237466467 h18597389542237466467 rfl [20,26,5,17,13,28,2,12,13] _ (by decide +kernel)
  have h37194779084474932935 : Rep 37194779084474932935 [4,28,11,7,21,16,25,4,21,12] :=
    step h37194779084474932934 start rfl [11,0,0,0,0,0,0,0,0] _ (by decide +kernel)
  have h74389558168949865870 : Rep 74389558168949865870 [2,26,14,26,25,10,8,19,23,19] :=
    step h37194779084474932935 h37194779084474932935 rfl [5,9,13,17,24,24,24,13,28] _ (by decide +kernel)
  have h148779116337899731740 : Rep 148779116337899731740 [1,0,0,0,0,0,0,0,0,0] :=
    step h74389558168949865870 h74389558168949865870 rfl [28,18,28,26,20,8,28,7,13] _ (by decide +kernel)
  have h297558232675799463480 : Rep 297558232675799463480 [1,0,0,0,0,0,0,0,0,0] :=
    step h148779116337899731740 h148779116337899731740 rfl [0,0,0,0,0,0,0,0,0] _ (by decide +kernel)
  have h297558232675799463481 : Rep 297558232675799463481 [0,1,0,0,0,0,0,0,0,0] :=
    step h297558232675799463480 start rfl [0,0,0,0,0,0,0,0,0] _ (by decide +kernel)
  exact h297558232675799463481

end Ten

open Ten

theorem revTen_natDegree : revTen.natDegree = 10 := card_degree

theorem revTen_dvd : revTen ∣ X^(29^14 : ℕ) - X := by
  have h : Rep (29^14) xList := cert14
  unfold Rep at h
  rwa [xList_eq] at h

private theorem sep_of_dvd {n : ℕ} (hn : 29 ∣ n) (h : revTen ∣ X^n - X) :
    revTen.Separable :=
  (galois_poly_separable (K := ZMod 29) 29 n hn).of_dvd h

theorem revTen_separable : revTen.Separable :=
  sep_of_dvd (n := 29^14) (dvd_pow (dvd_refl 29) (by decide)) revTen_dvd

theorem revTen_not_dvd : ¬ revTen ∣ X^(29^2 : ℕ) - X := by
  intro h
  let r : Coeffs := [1,9,15,12,23,6,5,20,19,9]
  have hr : Rep (29^2) r := cert2
  unfold Rep at hr
  have hd : revTen ∣ poly r - X := by
    convert dvd_sub h hr using 1
    ring
  have hn : poly r - X ≠ 0 := by
    intro he
    have h0 := congrArg (Polynomial.eval 0) he
    simp only [r, poly, eval_sub, eval_X, eval_add, eval_C, eval_mul, eval_zero,
      zero_mul, add_zero, sub_zero] at h0
    exact (by decide : (1 : ZMod 29) ≠ 0) h0
  have hu : (poly r - X).natDegree ≤ 9 := by
    simp only [r, poly, mul_zero, add_zero]
    compute_degree!
  have hl := natDegree_le_of_dvd hd hn
  rw [card_degree] at hl
  omega

end TaylorGalois
