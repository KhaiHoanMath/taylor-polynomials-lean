import TaylorGalois.AlphabetBlocks
import TaylorGalois.TwoMeans
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Topological oscillation in the bounded alphabet

The upper endpoint is unconditional over every characteristic-zero field.
A dense set of words with limiting other frequency zero then suffices for
oscillation on a dense Gδ. The next module obtains this density from the
one-degree probability estimate in the paper.
-/

noncomputable section
namespace TaylorGalois.Alphabet
open Finset Polynomial Filter Topology Frequency
open scoped Classical
variable {L : ℕ} [NeZero L] (K : Type*) [Field K]

/-- The paper's third frequency for the actual permutation actions. -/
def rate (w : Word L) := freq (Means.O (row K w))

theorem rate_bounds (w : Word L) (N : ℕ) : rate K w N ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hN : N = 0
  · simp [hN, rate, freq, mean]
  exact mean_mem (fun i => by simp [digit]; split <;> simp) (Nat.pos_of_ne_zero hN)

section Galois
variable [CharZero K]

theorem balanced_other (w : Word L) {k n : ℕ} (hk : 4 ≤ k)
    (hn : k+k ≤ n) (hc : ¬ k.Coprime (n+1)) :
    n ∈ Means.O (row K (balance w k)) := by
  have h := reducible K w (by omega : 1 < k) hn hc
  obtain ⟨hs,ha⟩ := Means.labels (row K (balance w k) n) (by rw [degree_row]; omega)
  rintro (h₁ | h₂)
  · exact h (hs.mp h₁).1.1
  · exact h (ha.mp h₂).1.1

/-- Taking N=k² absorbs the initial two blocks in the totient error. -/
theorem balanced_count (w : Word L) {k : ℕ} (hk : 4 ≤ k) :
    k*k ≤ #((Icc 3 (k*k)).filter (· ∈ Means.O (row K (balance w k)))) + 4*k*k.totient := by
  let N := k*k
  let S := (Icc 3 N).filter (· ∈ Means.O (row K (balance w k)))
  let T := (Icc 1 N).filter fun n => k.Coprime (n+1)
  have hsub : Icc 1 N ⊆ S ∪ (range (k+k) ∪ T) := by
    intro n hn
    have ⟨hn₁,hn₂⟩ := mem_Icc.mp hn
    by_cases h₁ : n < k+k
    · exact mem_union_right _ (mem_union_left _ (mem_range.mpr h₁))
    by_cases h₂ : k.Coprime (n+1)
    · exact mem_union_right _ (mem_union_right _ (mem_filter.mpr ⟨hn,h₂⟩))
    exact mem_union_left _ (mem_filter.mpr
      ⟨mem_Icc.mpr ⟨by omega,hn₂⟩, balanced_other K w hk (by omega) h₂⟩)
  have hk₀ : 0 < k := by omega
  have ht : #T ≤ k.totient * (k+1) := by
    have hh := Nat.Ico_filter_coprime_le 2 (k*k) hk₀.ne'
    rw [Nat.mul_div_cancel _ hk₀] at hh
    refine le_trans ?_ hh
    refine card_le_card_of_injOn (· + 1) ?_ (fun _ _ _ _ he => Nat.succ.inj he)
    intro n hn
    obtain ⟨hn,hc⟩ := mem_filter.mp hn
    obtain ⟨hn₁,hn₂⟩ := mem_Icc.mp hn
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by change 2 ≤ n+1; omega,by change n+1 < 2+N; omega⟩,hc⟩
  have hh : #(Icc 1 N) ≤ #S + (#(range (k+k)) + #T) :=
    (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _))
  rw [Nat.card_Icc, Nat.add_sub_cancel, card_range] at hh
  have hp := Nat.totient_pos.mpr hk₀
  change N ≤ #S + 4*k*k.totient
  have hfour : k+k+k.totient*(k+1) ≤ 4*k*k.totient := by
    nlinarith [Nat.totient_le k, Nat.mul_le_mul_left k hp]
  omega

/-- In every open cylinder we can force the other frequency arbitrarily
close to one at an arbitrarily late stage. -/
theorem high_extension (w : Word L) (m M : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : Word L, (∀ i < m, v i = w i) ∧ ∃ N ≥ M, 1 - ε < rate K v N := by
  obtain ⟨k,hk,h⟩ := small_ratio (T := 4 / ε) (m + M + 4)
  have hp : 0 < k := by omega
  have hk' : (0 : ℝ) < k := by exact_mod_cast hp
  refine ⟨balance w k, fun i hi => balance_prefix w (by omega), k*k, ?_, ?_⟩
  · exact le_trans (by omega : M ≤ k) (Nat.le_mul_of_pos_left _ hp)
  rw [rate, freq_eq_card, lt_div_iff₀ (by positivity), Nat.cast_mul]
  rw [div_mul_eq_mul_div, div_lt_iff₀ hε] at h
  have h' := mul_lt_mul_of_pos_left h hk'
  have hc := balanced_count K w (by omega : 4 ≤ k)
  have hR : (k:ℝ)*k ≤
      (((Icc 3 (k*k)).filter (· ∈ Means.O (row K (balance w k)))).card : ℝ) +
      4*k*k.totient := by exact_mod_cast hc
  linarith

end Galois

theorem isOpen_row {n : ℕ} (P : K[X] → Prop) :
    IsOpen {w : Word L | P (row K w n)} := by
  refine isOpen_pi_iff.mpr ?_
  intro w hw
  refine ⟨range n,fun i => {w i},fun i _ => ⟨isOpen_discrete _,rfl⟩,?_⟩
  intro v hv
  have he : row K v n = row K w n := by
    unfold row
    refine sum_congr rfl fun i hi => ?_
    have h : letter v i = letter w i := by
      cases i with
      | zero => rfl
      | succ i => exact hv i (by simpa using hi : i ∈ range n)
    rw [h]
  change P (row K v n)
  rw [he]
  exact hw

theorem rate_congr {m : ℕ} {v w : Word L} (h : ∀ i < m, v i = w i) :
    rate K v m = rate K w m := by
  rw [rate, rate, freq_eq_card, freq_eq_card]
  suffices he : (Icc 3 m).filter (· ∈ Means.O (row K v)) =
      (Icc 3 m).filter (· ∈ Means.O (row K w)) by rw [he]
  refine filter_congr fun n hn => ?_
  have he : row K v n = row K w n := by
    unfold row
    refine sum_congr rfl fun i hi => ?_
    have he : letter v i = letter w i := by
      cases i with
      | zero => rfl
      | succ i =>
        have hh := (mem_Icc.mp hn).2
        have hi' := mem_range.mp hi
        exact h i (by omega)
    rw [he]
  change ¬ (Means.symmetric (row K v n) ∨ Means.alternating (row K v n)) ↔
    ¬ (Means.symmetric (row K w n) ∨ Means.alternating (row K w n))
  rw [he]

theorem rate_open (P : ℝ → Prop) (N : ℕ) :
    IsOpen {w : Word L | P (rate K w N)} := by
  refine isOpen_pi_iff.mpr ?_
  intro w hw
  refine ⟨range N,fun i => {w i},fun i _ => ⟨isOpen_discrete _,rfl⟩,?_⟩
  intro v hv
  change P (rate K v N)
  rw [rate_congr K (v := v) (w := w) (fun i hi => hv i (mem_range.mpr hi))]
  exact hw

def visit (P : ℝ → Prop) (M : ℕ) : Set (Word L) :=
  {w | ∃ N ≥ M, P (rate K w N)}

theorem visit_open (P : ℝ → Prop) (M : ℕ) : IsOpen (visit K P M : Set (Word L)) := by
  unfold visit
  simp only [Set.ofPred_exists, Set.ofPred_and]
  exact isOpen_iUnion fun i => isOpen_const.inter (rate_open K P i)

variable [CharZero K]

theorem visit_high_dense {ε : ℝ} (hε : 0 < ε) (M : ℕ) :
    Dense (visit K (fun x => 1-ε < x) M : Set (Word L)) := by
  refine dense_iff_inter_open.mpr ?_
  rintro U hU ⟨w,hw⟩
  obtain ⟨I,u,hi,hsub⟩ := isOpen_pi_iff.mp hU w hw
  obtain ⟨v,hv,h⟩ := high_extension K w (I.sup id + 1) M hε
  refine ⟨v,hsub ?_,h⟩
  intro i hi'
  change v i ∈ u i
  rw [hv i (Nat.lt_succ_of_le (le_sup (f := id) hi'))]
  exact (hi _ hi').2



omit [CharZero K] in
private theorem rate_bound_up (w : Word L) :
    atTop.IsBoundedUnder (· ≤ ·) (rate K w) :=
  isBoundedUnder_of_eventually_le (Eventually.of_forall fun n => (rate_bounds K w n).2)

omit [CharZero K] in
private theorem rate_bound_down (w : Word L) :
    atTop.IsBoundedUnder (· ≥ ·) (rate K w) :=
  isBoundedUnder_of_eventually_ge (Eventually.of_forall fun n => (rate_bounds K w n).1)

omit [CharZero K] in
theorem upper_iff (w : Word L) :
    limsup (rate K w) atTop = 1 ↔ ∀ ε : ℝ, 0 < ε → ∀ M, ∃ N ≥ M, 1-ε < rate K w N := by
  have hc := (rate_bound_down K w).isCoboundedUnder_le
  have ht := le_limsup_iff (x := (1:ℝ)) hc (rate_bound_up K w)
  constructor
  · intro h ε hε
    exact frequently_atTop.mp (ht.mp h.ge (1-ε) (by linarith))
  · intro h
    refine le_antisymm (limsup_le_of_le hc
      (.of_forall fun n => (rate_bounds K w n).2)) (ht.mpr ?_)
    intro y hy
    exact frequently_atTop.mpr (by simpa using h (1-y) (by linarith))

omit [CharZero K] in
theorem lower_iff (w : Word L) :
    liminf (rate K w) atTop = 0 ↔ ∀ ε : ℝ, 0 < ε → ∀ M, ∃ N ≥ M, rate K w N < ε := by
  have hc := (rate_bound_up K w).isCoboundedUnder_ge
  have ht := liminf_le_iff (x := (0:ℝ)) hc (rate_bound_down K w)
  exact ⟨fun h ε hε => frequently_atTop.mp (ht.mp h.le ε hε),
    fun h => le_antisymm (ht.mpr fun ε hε => frequently_atTop.mpr (h ε hε))
      (le_liminf_of_le hc (.of_forall fun n => (rate_bounds K w n).1))⟩

/-- No random-polynomial input is used for the upper endpoint. -/
theorem dense_upper :
    Dense {w : Word L | limsup (rate K w) atTop = 1} ∧
    IsGδ {w : Word L | limsup (rate K w) atTop = 1} := by
  let U : ℕ × ℕ → Set (Word L) := fun p =>
    visit K (fun x => 1 - 1/((p.1 : ℝ)+1) < x) p.2
  have he : {w : Word L | limsup (rate K w) atTop = 1} = ⋂ p, U p := by
    ext w
    rw [Set.mem_ofPred_eq, upper_iff, Set.mem_iInter]
    constructor
    · intro hw p
      exact hw (1/((p.1 : ℝ)+1)) (by positivity) p.2
    · intro hw ε hε M
      obtain ⟨r,hr⟩ := exists_nat_one_div_lt hε
      obtain ⟨N,hN,hn⟩ := hw (r,M)
      exact ⟨N,hN,lt_trans (sub_lt_sub_left hr 1) hn⟩
  rw [he]
  have ho : ∀ p, IsOpen (U p) := fun _ => visit_open K _ _
  exact ⟨dense_iInter_of_isOpen ho (fun _ => visit_high_dense K (by positivity) _),
    IsGδ.iInter fun i => (ho i).isGδ⟩

omit [CharZero K] in
theorem lower_Gδ : IsGδ {w : Word L | liminf (rate K w) atTop = 0} := by
  let U : ℕ × ℕ → Set (Word L) := fun p =>
    visit K (fun x => x < 1/((p.1 : ℝ)+1)) p.2
  have he : {w : Word L | liminf (rate K w) atTop = 0} = ⋂ p, U p := by
    ext w
    rw [Set.mem_ofPred_eq, lower_iff, Set.mem_iInter]
    constructor
    · intro hw p
      exact hw (1/((p.1 : ℝ)+1)) (by positivity) p.2
    · intro hw ε hε M
      obtain ⟨r,hr⟩ := exists_nat_one_div_lt hε
      obtain ⟨N,hN,hn⟩ := hw (r,M)
      exact ⟨N,hN,lt_trans hn hr⟩
  rw [he]
  exact IsGδ.iInter fun p => (visit_open K _ _).isGδ

def oscillates (w : Word L) : Prop :=
  liminf (rate K w) atTop = 0 ∧ limsup (rate K w) atTop = 1

theorem oscillation_of_dense_zero
    (hd : Dense {w : Word L | Tendsto (rate K w) atTop (𝓝 0)}) :
    Dense {w : Word L | oscillates K w} ∧ IsGδ {w : Word L | oscillates K w} := by
  have h₀ : Dense {w : Word L | liminf (rate K w) atTop = 0} :=
    hd.mono (fun _ hw => Filter.Tendsto.liminf_eq hw)
  obtain ⟨h₁,h₁'⟩ := dense_upper (L := L) K
  exact ⟨Dense.inter_of_Gδ (lower_Gδ K) h₁' h₀ h₁, (lower_Gδ K).inter h₁'⟩

end TaylorGalois.Alphabet
