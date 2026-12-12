import TaylorGalois.PrescribePencil
import TaylorGalois.PrescribeConstruction

/-!
# The pencil at one coefficient

There is one positive-weight cover for each new segment of degree
at least two. A single weight-zero row records the roots of every
old segment. The free parameter uses h = X, and the pointed parameter
uses the full reversed section as h.
-/

noncomputable section
namespace TaylorGalois.Prescription.Specialization
open Polynomial Filter Topology Finset
open TaylorGalois.Hutchinson.Morse

variable {n : ℕ} {a : ℕ → ℚ} {b : Prop} [Decidable b]

def oldProduct (a : ℕ → ℚ) (n : ℕ) : ℚ[X] :=
  (∏ s ∈ range (n+1), ∏ r ∈ range s, segment a r (s-r)) * X

theorem oldProduct_positive (ha : ∀ i < n+1, 0 < a i) :
    0 < (oldProduct a n).natDegree := by
  unfold oldProduct
  have hn : (∏ s ∈ range (n+1), ∏ r ∈ range s, segment a r (s-r)) ≠ 0 := by
    refine prod_ne_zero_iff.mpr fun s hs => prod_ne_zero_iff.mpr fun r hr => ?_
    have hr' := mem_range.mp hr
    have hs' := mem_range.mp hs
    have hd := degree_segment (a:=a) (r:=r) (d:=s-r)
      (by rw [Nat.add_sub_of_le hr'.le]; exact (ha _ hs').ne')
    exact ne_zero_of_natDegree_gt (n:=0) (by omega)
  rw [natDegree_mul_X hn]
  omega

theorem old_cover {P : ℚ[X]} (hP : 0 < P.natDegree) :
    ∃ A : Cover, A.w = 0 ∧ (∀ t, A.D.eval t ≠ 0) ∧
      ∃ L : ℚ, L ≠ 0 ∧ ∀ k : ℕ, ∀ z : ℂ,
        (P.map (algebraMap ℚ ℂ)).eval z = 0 → ∃ i ∈ A.I, A.X i k = (L:ℂ)*z := by
  let g := P * C P.leadingCoeff⁻¹
  have hp := ne_zero_of_natDegree_gt hP
  have hg : g.Monic := monic_mul_leadingCoeff_inv hp
  have hd : 0 < g.natDegree := by
    rwa [show g = P * C P.leadingCoeff⁻¹ from rfl,natDegree_mul_C_of_isUnit
      (isUnit_iff_ne_zero.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hp)))]
  obtain ⟨L,hL,h⟩ := uniform_integral hg hd 0
  let φ := algebraMap ℚ ℂ
  let q := (g.map φ).scaleRoots (L:ℂ)
  have hq : q.Monic := (monic_scaleRoots_iff _).mpr (hg.map _)
  have hi : IntegralCoeffs q := by
    have hh := h 1 0 1
    rw [scaled_map _ hg.ne_zero,map_natCast] at hh
    simpa only [scaled,Polynomial.map_zero,reverse_zero,eval_zero,mul_zero,pow_zero,
      mul_one,map_zero,sub_zero] using hh
  let I := q.roots.toFinset
  let D := C (differences I id)
  have hd₀ : differences I id ≠ 0 := prod_ne_zero_iff.mpr fun i _ =>
    prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr (mem_erase.mp hj).1.symm
  have hq' : ∃ R : ℤ[X], R.Monic ∧ ∀ y, (R.map (algebraMap ℤ ℂ)).eval y = 0 ↔
      ∃ i ∈ I, i = y := by
    obtain ⟨R,hR,he⟩ := integral_lift hq hi
    exact ⟨R,hR,fun y => by rw [he];simp [I,mem_roots hq.ne_zero,IsRoot.def]⟩
  let A : Cover := ⟨I,fun i _ => i,0,id,D,fun _ _ => Branch.const _,
    fun i _ => by simp,
    Set.injOn_id _,SimpleZeros.const hd₀,Eventually.of_forall
      (fun _ => eval_C.symm),Eventually.of_forall (fun _ => hq')⟩
  refine ⟨A,rfl,fun t => by change D.eval t ≠ 0; unfold D; rwa [eval_C],
    L,by exact_mod_cast hL,?_⟩
  intro k z hz
  refine ⟨(L:ℂ)*z,Multiset.mem_toFinset.mpr ((mem_roots hq.ne_zero).mpr ?_),by simp [A]⟩
  rw [IsRoot.def,scaleRoots_eval_mul]
  unfold g
  rw [Polynomial.map_mul,eval_mul,hz,zero_mul,mul_zero]

def rowPoly (a : ℕ → ℚ) (n : ℕ) (i : Fin n) := row a i.val (n+1-i.val)

def control (a : ℕ → ℚ) (n : ℕ) (b : Prop) [Decidable b] : ℚ[X] :=
  if b then row a 0 (n+1) else X

theorem control_zero : (control a n b).eval 0 = 0 := by
  unfold control
  split <;> simp

theorem control_pos (ha : ∀ i < n+1, 0 < a i) : 0 < (control a n b).natDegree := by
  unfold control
  split
  · rw [row_degree (ha 0 (by omega)).ne']; omega
  · simp

theorem stage_pencil (hn : 1 ≤ n) (ha : ∀ i < n+1, 0 < a i) (hs : Stage n a)
    (i : Fin n) (b : Prop) [Decidable b] :
    ∃ A : Cover, Pencil (nextRow a n i) ((control a n b).map (algebraMap ℚ ℂ))
      (n+1).factorial (b ∧ i.val = 0) A := by
  let p := (n+1).factorial
  let d := (control a n b).natDegree
  have hd : 0 < d := control_pos ha
  obtain ⟨q,hq⟩ := Nat.dvd_factorial (show 0 < n+1-i.val by omega) (by omega : n+1-i.val ≤ n+1)
  let m := q * d
  have hp : 0 < p := Nat.factorial_pos _
  have hm : 0 < m := by
    have hq' : 0 < q := by
      by_contra! hh
      rw [Nat.eq_zero_of_le_zero hh,mul_zero] at hq
      exact hp.ne' hq
    exact Nat.mul_pos hq' hd
  have hb : m * (rowPoly a n i).natDegree = p * (control a n b).natDegree := by
    rw [rowPoly,row_degree (ha _ (by omega)).ne']
    unfold m p d
    rw [hq];ring
  have he : (rowPoly a n i).map (algebraMap ℚ ℂ) = nextRow a n i := map_row _ _ _
  rw [← he]
  refine pencil (by rw [he]; exact hs.2.1 i) 
    (by rw [he];exact next_simple (ha n (by omega)).ne' hs i) control_zero hd ?_ ?_ hb hp hm
  · rw [he,control]
    split
    · next hB =>
        rw [map_row]
        intro y z hy hy' hz'
        obtain ⟨e,h⟩ := next_critical hs i ⟨0,by omega⟩ y z hy hy' hz'
        exact ⟨⟨hB,e⟩,h⟩
    · rw [Polynomial.map_X]
      intro y z hy hy' hz'
      simp at hz'
  · rintro ⟨hB,hi⟩
    constructor
    · simp [control,hB,rowPoly,hi]
    · unfold m d
      rw [control,if_pos hB,row_degree (ha _ (by omega)).ne',hq,hi,Nat.sub_zero,mul_comm]

def assemble (O : Cover) (A : Fin n → Cover) : Option (Fin n) → Cover
  | none => O
  | some i => A i

theorem stage_package (hn : 1 ≤ n) (ha : ∀ i < n+1, 0 < a i) (hs : Stage n a)
    (b : Prop) [Decidable b] :
    ∃ A : Option (Fin n) → Cover, ∃ L : ℚ, L ≠ 0 ∧
      (∀ k : ℕ, ∀ z : ℂ, ((oldProduct a n).map (algebraMap ℚ ℂ)).eval z = 0 →
        ∃ i ∈ (A none).I, (A none).X i k = (L:ℂ)*z) ∧
      (∀ i, 0 < (A (some i)).w) ∧
      ∃ᶠ k in atTop, Independent (Cover.index A) (Cover.weight A) (fun i => Cover.coord A i k) ∧
        ∀ i : Fin n, Presents (A (some i)) k (fun y =>
          (nextRow a n i).eval y =
          ((control a n b).map (algebraMap ℚ ℂ)).eval (-((k:ℂ)⁻¹^(n+1).factorial)) ∧
          (b ∧ i.val = 0 → y ≠ -((k:ℂ)⁻¹^(n+1).factorial))) := by
  obtain ⟨O,_,hO,L,hL,ho⟩ := old_cover (oldProduct_positive ha)
  choose A hA using fun i => stage_pencil hn ha hs i b
  have hd (i j : Option (Fin n)) (hne : i ≠ j) (t : ℂ)
      (hi : (assemble O A i).D.eval t = 0) (hj : (assemble O A j).D.eval t = 0) : False := by
    cases i with
    | none => exact hO t hi
    | some i =>
      cases j with
      | none => exact hO t hj
      | some j =>
        exact Set.disjoint_left.mp (hs.2.2 (fun e : i = j => hne (congrArg some e)))
          ((hA i).2.1 t hi).2 ((hA j).2.1 t hj).2
  exact ⟨assemble O A,L,hL,ho,fun i => (hA i).1,
    (Cover.simultaneous _ hd).and_eventually (eventually_all.mpr fun i => (hA i).2.2)⟩

end TaylorGalois.Prescription.Specialization
