import TaylorGalois.AlphabetOrder
import TaylorGalois.AlphabetMain

/-!
# Constructing an oscillating continuation

Every search below is over finite words and rational comparisons.
A proof that the oscillating words are dense supplies termination.
It is erased from the program together with the density theorem's
probabilistic hypotheses.
-/

namespace TaylorGalois.Alphabet
open Prescription.Effective Finset Frequency

variable {L : ℕ} [NeZero L]

abbrev Block (L : ℕ) := Σ m : ℕ, Fin m → Fin L

def read (b : Block L) : Word L := fun i => if h : i < b.1 then b.2 ⟨i,h⟩ else 0

def cut (w : Word L) (m : ℕ) : Block L := ⟨m,fun i => w i.val⟩

theorem read_cut {m i : ℕ} (w : Word L) (hi : i < m) : read (cut w m) i = w i := by
  simp [read,cut,hi]

def rationalRate (w : Word L) (n : ℕ) : ℚ :=
  (#((Icc 3 n).filter (fun i => other w i)) : ℚ) / n

theorem rationalRate_eq (w : Word L) (n : ℕ) : (rationalRate w n : ℝ) = rate ℚ w n := by
  classical
  have he : (Icc 3 n).filter (fun i => other w i) =
      (Icc 3 n).filter (· ∈ Means.O (row ℚ w)) :=
    filter_congr fun _ hi => other_iff_mem w (mem_Icc.mp hi).1
  rw [rationalRate,rate,freq_eq_card,he]
  push_cast
  rfl

/-- One step certifies both visits. -/
def stepTest (a : Block L) (r : ℕ) (c : ℕ × Block L) : Prop :=
  a.1 < c.1 ∧ r ≤ c.1 ∧ c.1 ≤ c.2.1 ∧
  (∀ i : Fin a.1, read c.2 i.val = read a i.val) ∧
  rationalRate (read c.2) c.1 < 1 / ((r:ℚ)+1) ∧
  1 - 1 / ((r:ℚ)+1) < rationalRate (read c.2) c.2.1

instance (a : Block L) (r : ℕ) (c : ℕ × Block L) : Decidable (stepTest a r c) := by
  unfold stepTest
  infer_instance

theorem step_exists (hd : Dense {w : Word L | oscillates ℚ w}) (a : Block L) (r : ℕ) :
    ∃ c, stepTest a r c := by
  obtain ⟨w,hw,hlo,hhi⟩ := extend_of_dense hd (read a) a.1
  have he : 0 < 1 / ((r:ℝ)+1) := by positivity
  obtain ⟨m,hm,h₁⟩ := (lower_iff ℚ w).mp hlo _ he (max (a.1+1) r)
  obtain ⟨n,hn,h₂⟩ := (upper_iff ℚ w).mp hhi _ he m
  refine ⟨(m,cut w n),by change a.1 < m; omega, (le_max_right _ _).trans hm,hn,?_,?_,?_⟩
  · intro i
    exact (read_cut w (by have := i.isLt; omega)).trans (hw _ i.isLt)
  · apply Rat.cast_lt (K := ℝ) |>.mp
    rw [rationalRate_eq,rate_congr ℚ (w := w) (fun _ hi => read_cut w (hi.trans_le hn))]
    push_cast
    exact h₁
  · apply Rat.cast_lt (K := ℝ) |>.mp
    rw [rationalRate_eq]
    change _ < rate ℚ (read (cut w n)) n
    rw [rate_congr ℚ (m := n) (w := w) (fun _ hi => read_cut w hi)]
    push_cast
    exact h₂

variable (hd : Dense {w : Word L | oscillates ℚ w}) (a : Block L)

def step (r : ℕ) := search (stepTest a r) (step_exists hd a r)

def stage : ℕ → Block L
  | 0 => a
  | r+1 => (step hd (stage r) r).val.2

theorem stage_lt (r : ℕ) : (stage hd a r).1 < (stage hd a (r+1)).1 :=
  let h := (step hd (stage hd a r) r).prop
  h.1.trans_le h.2.2.1

theorem stage_ge (r : ℕ) : r ≤ (stage hd a r).1 := by
  induction r with
  | zero => exact Nat.zero_le _
  | succ r ih => exact Nat.succ_le_of_lt (ih.trans_lt (stage_lt hd a r))

theorem stage_agree {r s i : ℕ} (hrs : r ≤ s) (hi : i < (stage hd a r).1) :
    read (stage hd a s) i = read (stage hd a r) i := by
  induction s,hrs using Nat.le_induction with
  | base => rfl
  | succ s hrs ih =>
    have hm := strictMono_nat_of_lt_succ (fun t => stage_lt hd a t)
    exact ((step hd (stage hd a s) s).prop.2.2.2.1
      ⟨i, hi.trans_le (hm.monotone hrs)⟩).trans ih

/-- The ith letter is read after i+1 successful searches. -/
def continuation : Word L := fun i => read (stage hd a (i+1)) i

theorem continuation_stage (r : ℕ) {i : ℕ} (hi : i < (stage hd a r).1) :
    continuation hd a i = read (stage hd a r) i := by
  rcases le_total r (i+1) with h|h
  · exact stage_agree hd a h hi
  · exact (stage_agree hd a h (Nat.lt_of_succ_le (stage_ge hd a (i+1)))).symm

theorem continuation_prefix : ∀ i < a.1, continuation hd a i = read a i :=
  fun i hi => continuation_stage hd a 0 (i := i) hi


theorem continuation_visits (r : ℕ) : ∃ m ≥ r, ∃ n ≥ r,
    rate ℚ (continuation hd a) m < 1 / ((r:ℝ)+1) ∧
    1 - 1 / ((r:ℝ)+1) < rate ℚ (continuation hd a) n := by
  let c := step hd (stage hd a r) r
  obtain ⟨_,hm,hn,_,h₁,h₂⟩ := c.prop
  have h₁' := (Rat.cast_lt (K := ℝ)).mpr h₁
  have h₂' := (Rat.cast_lt (K := ℝ)).mpr h₂
  push_cast at h₁' h₂'
  rw [rationalRate_eq] at h₁' h₂'
  refine ⟨c.val.1,hm,c.val.2.1,hm.trans hn,?_,?_⟩
  · rw [rate_congr ℚ (w := read c.val.2) (fun i hi =>
      continuation_stage hd a (r+1) (i := i) (hi.trans_le hn))]
    exact h₁'
  · rw [rate_congr ℚ (m := c.val.2.1) (w := read c.val.2) (fun i hi =>
      continuation_stage hd a (r+1) (i := i) hi)]
    exact h₂'

theorem continuation_oscillates (F : Type*) [Field F] [NumberField F] :
    oscillates F (continuation hd a) := by
  apply (oscillates_iff F _).mp
  rw [oscillates,lower_iff,upper_iff]
  have hb (ε : ℝ) (hε : 0 < ε) (M : ℕ) :
      ∃ m ≥ M, ∃ n ≥ M, rate ℚ (continuation hd a) m < ε ∧
        1 - ε < rate ℚ (continuation hd a) n := by
    obtain ⟨r,hr⟩ := exists_nat_one_div_lt hε
    obtain ⟨m,hm,n,hn,h₁,h₂⟩ := continuation_visits hd a (max M r)
    have hle : 1 / (((max M r:ℕ):ℝ)+1) < ε :=
      lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
        (add_le_add_left (by exact_mod_cast le_max_right M r) 1)) hr
    exact ⟨m,(le_max_left _ _).trans hm,n,(le_max_left _ _).trans hn,h₁.trans hle,
      lt_trans (sub_lt_sub_left hle _) h₂⟩
  constructor
  · intro ε hε M
    obtain ⟨m,hm,_,_,h,_⟩ := hb ε hε M
    exact ⟨m,hm,h⟩
  · intro ε hε M
    obtain ⟨_,_,n,hn,_,h⟩ := hb ε hε M
    exact ⟨n,hn,h⟩

/-- A single algorithm, uniform in the alphabet size and prescribed prefix. -/
def oscillatingWord (hL : 26 ≤ L) (h : FourPrimeEstimate L) (b : Block L) : Word L :=
  continuation (proposition_2_12 ℚ hL h).2.1 b

theorem oscillatingWord_spec (hL : 26 ≤ L) (h : FourPrimeEstimate L) (b : Block L)
    (F : Type*) [Field F] [NumberField F] :
    (∀ i < b.1, oscillatingWord hL h b i = read b i) ∧ oscillates F (oscillatingWord hL h b) :=
  ⟨continuation_prefix _ b,continuation_oscillates _ b F⟩

end TaylorGalois.Alphabet
