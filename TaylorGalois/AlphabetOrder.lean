import TaylorGalois.AlphabetFields
import TaylorGalois.PrescribeModel

/-!
# An executable test for the third label

List the roots of the input polynomial and all conjugates of a primitive
element in a single number field. Equality modulo its defining polynomial
then tests when two conjugates induce the same permutation of the roots.
Counting the first occurrence of each permutation gives the group order.
No simplicity hypothesis on the roots is needed for this computation.
-/

namespace TaylorGalois.Alphabet
open Polynomial Prescription.Effective Prescription.Specialization Finset

/-- The search packet for a nonzero rational polynomial. -/
abbrev Packet (P : ℚ[X]) :=
  Σ A : ℤ[X], (Fin P.natDegree → ℚ[X]) × (Fin (liftInt A).natDegree → ℚ[X])

def validPacket (P : ℚ[X]) (c : Packet P) :=
  irreducibleTest c.1 = true ∧ listingTest (liftInt c.1) P c.2.1 ∧
    listingTest (liftInt c.1) (liftInt c.1) c.2.2

instance (P : ℚ[X]) (c : Packet P) : Decidable (validPacket P c) := by
  unfold validPacket
  infer_instance

theorem validPacket_exists (P : ℚ[X]) : ∃ c, validPacket P c := by
  obtain ⟨x,hx⟩ := exists_listing P
  obtain ⟨A,α,e,hA,hm,he,hg⟩ := model_exists x
  obtain ⟨y,hy⟩ := exists_listing (liftInt A)
  have hb (i : Fin (liftInt A).natDegree) : ∃ b : ℚ[X], aeval α b = y i := by
    obtain ⟨φ,hφ⟩ := hm.lift _ ((hy.root_iff hm.monic.ne_zero _).mpr ⟨i,rfl⟩)
    rw [← hφ]
    exact hg φ
  choose b hb using hb
  exact ⟨⟨A,e,b⟩,hA,(hm.listingTest_iff _ _).mpr (by simpa only [he] using hx),
    (hm.listingTest_iff _ _).mpr (by simpa only [hb] using hy)⟩

def firstAction (P M : ℚ[X]) (e : Fin P.natDegree → ℚ[X])
    (b : Fin M.natDegree → ℚ[X]) (i : Fin M.natDegree) : Prop :=
  ∀ j : Fin M.natDegree, j < i → ¬ ∀ k : Fin P.natDegree,
    same M (compose (e k) (b i)) (compose (e k) (b j))

instance (P M : ℚ[X]) (e : Fin P.natDegree → ℚ[X])
    (b : Fin M.natDegree → ℚ[X]) (i : Fin M.natDegree) :
    Decidable (firstAction P M e b i) := by
  unfold firstAction
  infer_instance

def orderFrom (P M : ℚ[X]) (e : Fin P.natDegree → ℚ[X]) (b : Fin M.natDegree → ℚ[X]) :=
  #(univ.filter (firstAction P M e b))

private theorem card_first {α : Type*} {n : ℕ} {f : Fin n → α} (hs : Function.Surjective f)
    {p : Fin n → Prop} [DecidablePred p] (hp : ∀ i, p i ↔ ∀ j < i, f i ≠ f j) :
    #(univ.filter p) = Nat.card α := by
  classical
  let S := univ.filter p
  let g : S → α := fun i => f i.val
  have hbij : Function.Bijective g := by
    constructor
    · intro i j h
      apply Subtype.ext
      rcases lt_trichotomy i.val j.val with hlt|he|hgt
      · exact ((hp j.val).mp (mem_filter.mp j.prop).2 i.val hlt h.symm).elim
      · exact he
      · exact ((hp i.val).mp (mem_filter.mp i.prop).2 j.val hgt h).elim
    · intro a
      let T := univ.filter (fun i => f i = a)
      obtain ⟨i,hi⟩ := hs a
      have ht : T.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
      have he := (mem_filter.mp (T.min'_mem ht)).2
      have hmin : p (T.min' ht) := by
        refine (hp _).mpr fun j hj hj' => hj.not_ge ?_
        exact T.min'_le j (mem_filter.mpr ⟨mem_univ _,hj'.symm.trans he⟩)
      exact ⟨⟨_,mem_filter.mpr ⟨mem_univ _,hmin⟩⟩,he⟩
  simpa only [Nat.card_eq_fintype_card (α := S), Fintype.card_coe] using Nat.card_congr (Equiv.ofBijective g hbij)


private theorem act_eq {P : ℚ[X]} [Fact ((P.map (algebraMap ℚ Qbar)).Splits)]
    {x : Fin P.natDegree → Qbar} (hp : P ≠ 0) (hx : Listed P x) (φ ψ : AutQ) :
    Transfer.act P Qbar φ = Transfer.act P Qbar ψ ↔ ∀ k, φ (x k) = ψ (x k) := by
  have hmem (z : Qbar) : z ∈ P.rootSet Qbar ↔ ∃ k, z = x k :=
    (mem_rootSet_of_ne hp).trans ((Prescription.Effective.root_iff P z).symm.trans
      (hx.root_iff hp z))
  have he (τ : AutQ) (z : P.rootSet Qbar) :
      ((Transfer.act P Qbar τ) z).val = τ z := Gal.galActionHom_restrict P Qbar τ z
  constructor
  · intro h k
    let z : P.rootSet Qbar := ⟨x k,(hmem _).mpr ⟨k,rfl⟩⟩
    exact (he φ z).symm.trans (h ▸ he ψ z)
  · intro h
    apply Equiv.Perm.ext
    intro z
    apply Subtype.ext
    rw [he,he]
    obtain ⟨i,hi⟩ := (hmem _).mp z.prop
    rw [hi,h]

theorem orderFrom_eq {P M : ℚ[X]} {α : Qbar} (hp : P ≠ 0)
    (hm : Model M α) {e : Fin P.natDegree → ℚ[X]} {b : Fin M.natDegree → ℚ[X]}
    (he : listingTest M P e) (hb : listingTest M M b) :
    orderFrom P M e b = Nat.card P.Gal := by
  classical
  let : Fact ((P.map (algebraMap ℚ Qbar)).Splits) := ⟨IsAlgClosed.splits _⟩
  have hx := (hm.listingTest_iff _ _).mp he
  have hy := (hm.listingTest_iff _ _).mp hb
  choose φ hφ using fun i => hm.lift _ ((hy.root_iff hm.monic.ne_zero _).mpr ⟨i,rfl⟩)
  let f : Fin M.natDegree → (Transfer.act P Qbar).range :=
    fun i => ⟨_,φ i,rfl⟩
  have hs : Function.Surjective f := by
    rintro ⟨_,σ,rfl⟩
    have hz : Root M (σ α) := by
      rw [Prescription.Effective.root_iff,aeval_algHom_apply,
        (Prescription.Effective.root_iff _ _).mp hm.root,map_zero]
    obtain ⟨i,hi⟩ := (hy.root_iff hm.monic.ne_zero _).mp hz
    refine ⟨i,Subtype.ext ((act_eq hp hx _ _).mpr ?_)⟩
    exact fun k => (conjugate_eval (hφ i).symm (e k)).symm.trans
      (conjugate_eval hi.symm (e k))
  rw [← Transfer.card_act P Qbar]
  apply card_first hs
  intro i
  refine forall_congr' fun j => imp_congr_right fun _ => not_congr ?_
  rw [Subtype.ext_iff]
  change _ ↔ Transfer.act P Qbar (φ i) = Transfer.act P Qbar (φ j)
  rw [act_eq hp hx]
  exact forall_congr' fun k => by
    rw [hm.same_iff,conjugate_eval (hφ i).symm,conjugate_eval (hφ j).symm]

/-- The order of the Galois group of a nonzero rational polynomial,
computed without a factorization oracle. -/
def galoisOrder (P : ℚ[X]) : ℕ :=
  let c := (search (validPacket P) (validPacket_exists P)).val
  orderFrom P (liftInt c.1) c.2.1 c.2.2

theorem galoisOrder_spec {P : ℚ[X]} (hp : P ≠ 0) : galoisOrder P = Nat.card P.Gal := by
  let c := search (validPacket P) (validPacket_exists P)
  obtain ⟨hA,he,hb⟩ := c.prop
  obtain ⟨α,hm⟩ := model_of_pass hA
  exact orderFrom_eq hp hm he hb


private theorem factorial_gap {n d : ℕ} (hn : 3 ≤ n) (hd : d < n) :
    2 * d.factorial < n.factorial := by
  cases n with
  | zero => omega
  | succ n =>
    rw [Nat.factorial_succ]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.factorial_le (Nat.le_of_lt_succ hd)))
      (Nat.mul_lt_mul_of_pos_right hn (Nat.factorial_pos _))

/-- At degree at least three, the order test already rules out repeated
roots. Index at most two characterizes containment of the alternating group. -/
theorem good_iff_order {P : ℚ[X]} (hn : 3 ≤ P.natDegree) :
    Means.symmetric P ∨ Means.alternating P ↔ P.natDegree.factorial ≤ 2 * Nat.card P.Gal := by
  classical
  let S := P.rootSet P.SplittingField
  let G := Central.image P
  have hs : P.Separable ↔ Nat.card S = P.natDegree := by
    rw [Nat.card_eq_fintype_card]
    exact (card_rootSet_eq_natDegree_iff_of_splits (ne_zero_of_natDegree_gt (n := 0) (by omega))
      (SplittingField.splits P)).symm
  have hi : G.index * Nat.card G = (Nat.card S).factorial :=
    (Subgroup.index_mul_card G).trans Nat.card_perm
  rw [good_iff _ (by omega),hs,← Central.card_image]
  change (Nat.card S = P.natDegree ∧ alternatingGroup S ≤ G) ↔ _
  constructor
  · rintro ⟨hS,hG⟩
    have : Nontrivial S := by
      rw [← Fintype.one_lt_card_iff_nontrivial,← Nat.card_eq_fintype_card,hS]; omega
    rw [← hS,← Nat.card_perm,← two_mul_nat_card_alternatingGroup]
    exact Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective hG))
  · intro h
    have hS : Nat.card S = P.natDegree := by
      apply le_antisymm (P.ncard_rootSet_le _)
      by_contra! hlt
      have hcard : Nat.card G ≤ (Nat.card S).factorial := by
        rw [← hi]
        exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero G.index_ne_zero_of_finite)
      exact (factorial_gap hn hlt).not_ge (h.trans (Nat.mul_le_mul_left _ hcard))
    refine ⟨hS,Equiv.Perm.alternatingGroup_le_of_index_le_two ?_⟩
    exact Nat.le_of_mul_le_mul_right (hi.le.trans (hS.symm ▸ h)) (Nat.card_pos (α := G))

variable {L : ℕ} [NeZero L]

def code (w : Word L) (n : ℕ) : ℚ[X] :=
  build (n+1) (fun j => (if j = 0 then 0 else w (j-1)).val + 1)

theorem code_eq (w : Word L) (n : ℕ) : code w n = row ℚ w n := by
  ext i
  by_cases hi : i ≤ n <;> simp [code,coeff_row,letter,hi]

def other (w : Word L) (n : ℕ) := decide (2 * galoisOrder (code w n) < n.factorial)

theorem other_iff_mem (w : Word L) {n : ℕ} (hn : 3 ≤ n) :
    other w n = true ↔ n ∈ Means.O (row ℚ w) := by
  have hd := degree_row ℚ w n
  change _ ↔ ¬ (Means.symmetric (row ℚ w n) ∨ Means.alternating (row ℚ w n))
  rw [good_iff_order (by omega),hd,other,code_eq,
    galoisOrder_spec (ne_zero_of_natDegree_gt (n := 0) (by omega)),decide_eq_true_eq,not_le]

end TaylorGalois.Alphabet
