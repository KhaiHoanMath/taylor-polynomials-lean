import TaylorGalois.CountFieldEnumerateBound
import TaylorGalois.CountFieldCompute

/-!
# Executable enumeration of the signed square classes

The only field data are the integer multiplication matrices of an integral
basis. The algorithm reads the absolute discriminant from the trace pairing,
lists its squarefree divisors with both signs, and checks a finite box of
possible square roots for each signed integer. The test compares integer
multiplication matrices, so it does not use a decision procedure for
squareness in an abstract field. Composing with the congruence counts gives
a rational approximation with a certified error.
-/

namespace TaylorGalois.Binomial.CountField.Enumeration

open NumberField Module Finset Matrix

variable {n : ℕ}

/-- Integer interval centered at zero. -/
def interval (r : ℕ) : Finset ℤ :=
  (range (2*r+1)).image (fun j : ℕ => (j:ℤ) - r)

/-- The coordinate box from the trace estimate. -/
def box (m : Table n) (d : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun i => interval (radius m d i)

/-- Matrix of multiplication by an element given in integral coordinates. -/
def act (m : Table n) (u : Fin n → ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  ∑ i, u i • m i

/-- Test squareness of a rational integer in the number field. -/
def isSquare (m : Table n) (D : ℤ) : Bool :=
  decide (∃ u ∈ box m D.natAbs, act m u ^ 2 = (D : Matrix (Fin n) (Fin n) ℤ))

/-- Signed squarefree classes in the format used by `CountField.approximate`.
A pair `(s,d)` represents the signed integer `(-1)^s d`. -/
def enumerate (m : Table n) : Finset (ℕ × ℕ) :=
  ((range 2) ×ˢ ((gram m).det.natAbs.divisors.filter Squarefree)).filter
    (fun k => isSquare m ((-1:ℤ)^k.1 * k.2))

/-- Compute the constant from the multiplication table, numerator,
denominator and requested precision. -/
def evaluate (m : Table n) (a : ℤ) (b N : ℕ) : ℚ :=
  approximate (enumerate m) a b N

variable {F : Type*} [Field F] [NumberField F] (b : Basis (Fin n) ℤ (𝓞 F))

omit [NumberField F] in
/-- It suffices to verify products of pairs of basis elements. -/
theorem table_iff {m : Table n} :
    m = table b ↔ ∀ i j, (∑ k, m i k j • b k) = b i * b j := by
  constructor
  · rintro rfl i j
    simp only [table,Algebra.leftMulMatrix_eq_repr_mul,b.sum_repr]
  intro h
  funext i
  ext j k
  rw [table,Algebra.leftMulMatrix_eq_repr_mul,← h i k]
  simp only [map_sum,map_smul,Finsupp.finsetSum_apply,Finsupp.smul_apply,Basis.repr_self]
  simp [Finsupp.single_apply]

private theorem mem_interval {r : ℕ} {z : ℤ} (h : z.natAbs ≤ r) : z ∈ interval r := by
  refine mem_image.mpr ⟨(z + r).toNat,mem_range.mpr ?_,?_⟩ <;> omega

omit [NumberField F] in
private theorem act_eq (u : Fin n → ℤ) :
    act (table b) u = Algebra.leftMulMatrix b (∑ i, u i • b i) := by
  simp only [act,table,map_sum,map_zsmul]

omit [NumberField F] in
private theorem integer_root {D : ℤ} (h : IsSquare (D : F)) :
    ∃ x : 𝓞 F, x ^ 2 = (D : 𝓞 F) := by
  obtain ⟨x,hx⟩ := h
  have hx' : x ^ 2 = (D:F) := by rw [sq,hx]
  have hi : IsIntegral ℤ x := IsIntegral.of_pow (by decide : 0 < 2)
    (hx'.symm ▸ isIntegral_intCast D)
  have hmem : x ∈ integralClosure ℤ F := hi
  let y : 𝓞 F := ⟨x,hmem⟩
  refine ⟨y,RingOfIntegers.ext ?_⟩
  change algebraMap (𝓞 F) F _ = algebraMap (𝓞 F) F _
  rw [map_pow,map_intCast]
  exact hx'

/-- The bounded search is exact for every integer radicand. -/
theorem isSquare_iff (D : ℤ) : isSquare (table b) D = true ↔ IsSquare (D : F) := by
  rw [isSquare,decide_eq_true_eq]
  constructor
  · rintro ⟨u,_,hu⟩
    rw [act_eq,← map_pow,← map_intCast (Algebra.leftMulMatrix b)] at hu
    have he := (Algebra.leftMulMatrix_injective b) hu
    apply_fun algebraMap (𝓞 F) F at he
    rw [map_intCast,map_pow,sq] at he
    exact ⟨_,he.symm⟩
  · intro h
    obtain ⟨x,hx⟩ := integer_root h
    refine ⟨fun i => b.repr x i,Fintype.mem_piFinset.mpr (fun i =>
      mem_interval (coordinate_bound b hx i)),?_⟩
    rw [act_eq,b.sum_repr,← map_pow,hx,map_intCast]

/-- The computed list contains exactly the required field square classes. -/
theorem enumerate_eq : enumerate (table b) = classes F 1 := by
  ext k
  let D : ℤ := (-1:ℤ)^k.1 * k.2
  have hD : D.natAbs = k.2 := by simp [D,Int.natAbs_mul,Int.natAbs_pow]
  have he : (D:F) = (-1:F)^k.1 * (↑(1:ℤ)) * k.2 := by simp [D]
  simp only [enumerate,mem_filter,mem_product,mem_range,Nat.mem_divisors,
    determinant,isSquare_iff,mem_classes,Class]
  change ((_ ∧ _ ∧ _) ∧ IsSquare (D : F)) ↔ _
  constructor
  · rintro ⟨⟨hs,_,hd⟩,h⟩
    exact ⟨one_ne_zero,by omega,hd,he ▸ h⟩
  · rintro ⟨_,hs,hd,h⟩
    rw [← he] at h
    obtain ⟨x,hx⟩ := integer_root h
    have hv := radicand_dvd b (hD.symm ▸ hd) hx
    rw [hD] at hv
    exact ⟨⟨by omega,⟨hv,Int.natAbs_ne_zero.mpr (discr_ne_zero F)⟩,hd⟩,h⟩

/-- The algorithm computes the leading constant of Theorem C from any
integral basis multiplication table, to within `1/(N+1)` from below. -/
theorem evaluate_error {m : Table n} (hm : m = table b)
    {a : ℤ} (ha : a ≠ 0) {q : ℕ} (hq : 0 < q) (N : ℕ) :
    constant F a q - evaluate m a q N ∈ Set.Icc (0:ℝ) (1/((N:ℝ)+1)) := by
  rw [hm,evaluate,enumerate_eq]
  exact approximation_error F ha hq N

/-- A single table of the field degree computes all the constants for the
field, independently of the rational parameter and the target precision. -/
theorem exists_table (K : Type*) [Field K] [NumberField K] :
    ∃ m : Table (finrank ℚ K), enumerate m = classes K 1 ∧
      ∀ (a : ℤ) (q N : ℕ), a ≠ 0 → 0 < q →
        constant K a q - evaluate m a q N ∈ Set.Icc (0:ℝ) (1/((N:ℝ)+1)) := by
  rw [← RingOfIntegers.rank]
  let B := finBasis ℤ (𝓞 K)
  exact ⟨table B,enumerate_eq B,fun _ _ N ha hq => evaluate_error B rfl ha hq N⟩

end TaylorGalois.Binomial.CountField.Enumeration
