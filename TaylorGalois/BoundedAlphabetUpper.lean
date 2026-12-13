import TaylorGalois.AlphabetFields

/-!
# An unconditional computable continuation with upper other frequency one

For every nonempty alphabet `1,...,L`, every finite prefix has a computable
continuation whose other frequency has limsup one over every
characteristic-zero field. The algorithm searches only for a small totient
ratio and complements a block of letters. It does not use a Galois-group
algorithm, a probability estimate, or the four-prime theorem.

This proves the effective upper-endpoint half of the bounded-alphabet
construction. It makes no assertion about the lower endpoint.
-/

namespace TaylorGalois.Alphabet.Upper
open Finset Filter Topology

variable {L : ℕ} [NeZero L]

/-- A finite prefix, indexed immediately after the constant coefficient. -/
abbrev Prefix (L : ℕ) := Σ m : ℕ, Fin m → Fin L

/-- Extend a prefix by the letter one. -/
def read (b : Prefix L) : Word L := fun i => if h : i < b.1 then b.2 ⟨i,h⟩ else 0

/-- Retain the first m letters of a word. -/
def cut (w : Word L) (m : ℕ) : Prefix L := ⟨m, fun i => w i.val⟩

theorem read_cut {m i : ℕ} (w : Word L) (hi : i < m) :
    read (cut w m) i = w i := by
  simp [read, cut, hi]

/-- The arithmetic test used in the search for the next balancing block. -/
def test (m r k : ℕ) : Prop := m + r + 4 < k ∧ 4 * (r+1) * k.totient < k

instance (m r k : ℕ) : Decidable (test m r k) := by
  unfold test
  infer_instance

private theorem test_exists (m r : ℕ) : ∃ k, test m r k := by
  obtain ⟨k,hk,hr⟩ := small_ratio (T := 4 * ((r:ℝ)+1)) (m+r+4)
  exact ⟨k,hk,by exact_mod_cast hr⟩

/-- The least balancing length passing a decidable integer test. -/
def length (m r : ℕ) : ℕ := Nat.find (test_exists m r)

theorem length_spec (m r : ℕ) : test m r (length m r) :=
  Nat.find_spec (test_exists m r)

/-- Append a complementary block and enough ones to record a high-frequency
section. Every coefficient of the output still lies in the original alphabet. -/
def extend (b : Prefix L) (r : ℕ) : Prefix L :=
  let k := length b.1 r
  cut (balance (read b) k) (k*k)

theorem extend_length (b : Prefix L) (r : ℕ) :
    (extend b r).1 = length b.1 r * length b.1 r := rfl

theorem extend_lt (b : Prefix L) (r : ℕ) : b.1 < (extend b r).1 := by
  have hk := (length_spec b.1 r).1
  rw [extend_length]
  exact lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left _ (by omega))

theorem extend_prefix (b : Prefix L) (r : ℕ) {i : ℕ} (hi : i < b.1) :
    read (extend b r) i = read b i := by
  have hk := (length_spec b.1 r).1
  have hi' : i < length b.1 r * length b.1 r := hi.trans (extend_lt b r)
  rw [extend, read_cut _ hi']
  exact balance_prefix (read b) (by omega)

/-- Quantified high-frequency guarantee for a single completed stage. -/
theorem extend_rate (K : Type*) [Field K] [CharZero K] (b : Prefix L) (r : ℕ) :
    1 - 1 / ((r:ℝ)+1) < rate K (read (extend b r)) (extend b r).1 := by
  classical
  let k := length b.1 r
  have hk : 4 ≤ k := by have := (length_spec b.1 r).1; unfold k; omega
  have hp : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hsmall : 4 * ((r:ℝ)+1) * k.totient < k := by
    exact_mod_cast (length_spec b.1 r).2
  change 1 - 1 / ((r:ℝ)+1) < rate K (read (cut (balance (read b) k) (k*k))) (k*k)
  rw [rate_congr K (w := balance (read b) k) (fun i hi => read_cut _ hi),
    rate, Frequency.freq_eq_card, lt_div_iff₀ (by positivity), Nat.cast_mul]
  have hc := balanced_count K (read b) hk
  have hc' : (k:ℝ)*k ≤
      (((Icc 3 (k*k)).filter (· ∈ Means.O (row K (balance (read b) k)))).card : ℝ) +
      4*k*k.totient := by exact_mod_cast hc
  have hs : 4 * (k.totient:ℝ) < k / ((r:ℝ)+1) := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith only [hsmall]
  have hh := mul_lt_mul_of_pos_left hs hp
  have hr : (r:ℝ)+1 ≠ 0 := by positivity
  field_simp at hh ⊢
  nlinarith only [hc', hh, hp, Nat.cast_nonneg (α := ℝ) r]

/-- Finite prefix after r balancing stages. -/
def stage (b : Prefix L) : ℕ → Prefix L
  | 0 => b
  | r+1 => extend (stage b r) r

theorem stage_lt (b : Prefix L) (r : ℕ) : (stage b r).1 < (stage b (r+1)).1 :=
  extend_lt (stage b r) r

theorem stage_ge (b : Prefix L) (r : ℕ) : r ≤ (stage b r).1 := by
  induction r with
  | zero => exact Nat.zero_le _
  | succ r ih => exact Nat.succ_le_of_lt (ih.trans_lt (stage_lt b r))

theorem stage_agree (b : Prefix L) {r s i : ℕ} (hrs : r ≤ s)
    (hi : i < (stage b r).1) : read (stage b s) i = read (stage b r) i := by
  induction s, hrs using Nat.le_induction with
  | base => rfl
  | succ s hrs ih =>
    have hm := strictMono_nat_of_lt_succ (fun t => stage_lt b t)
    exact (extend_prefix (stage b s) s (hi.trans_le (hm.monotone hrs))).trans ih

private theorem covering_stage (b : Prefix L) (i : ℕ) :
    ∃ r, i < (stage b r).1 :=
  ⟨i+1, Nat.lt_of_succ_le (stage_ge b (i+1))⟩

/-- Stop as soon as the requested coefficient has been fixed. -/
def firstStage (b : Prefix L) (i : ℕ) : ℕ := Nat.find (covering_stage b i)

theorem firstStage_covers (b : Prefix L) (i : ℕ) :
    i < (stage b (firstStage b i)).1 := Nat.find_spec (covering_stage b i)

/-- A total coefficient algorithm, uniform in L and the initial prefix. -/
def word (b : Prefix L) : Word L := fun i => read (stage b (firstStage b i)) i

theorem word_stage (b : Prefix L) (r : ℕ) {i : ℕ} (hi : i < (stage b r).1) :
    word b i = read (stage b r) i := by
  rcases le_total r (firstStage b i) with h | h
  · exact stage_agree b h hi
  · exact (stage_agree b h (firstStage_covers b i)).symm

theorem word_prefix (b : Prefix L) : ∀ i < b.1, word b i = read b i :=
  fun i hi => word_stage b 0 (i := i) hi

/-- Explicit subsequence of degrees at which the other frequency tends to one. -/
theorem word_visits (K : Type*) [Field K] [CharZero K] (b : Prefix L) (r : ℕ) :
    r < (stage b (r+1)).1 ∧
      1 - 1 / ((r:ℝ)+1) < rate K (word b) (stage b (r+1)).1 := by
  refine ⟨(stage_ge b r).trans_lt (stage_lt b r), ?_⟩
  rw [rate_congr K (w := read (stage b (r+1))) (fun i hi => word_stage b (r+1) hi)]
  exact extend_rate K (stage b r) r

/-- The same computable continuation works over every characteristic-zero field. -/
theorem word_limsup (K : Type*) [Field K] [CharZero K] (b : Prefix L) :
    limsup (rate K (word b)) atTop = 1 := by
  apply (upper_iff K (word b)).mpr
  intro ε hε M
  obtain ⟨r,hr⟩ := exists_nat_one_div_lt hε
  obtain ⟨hN,hv⟩ := word_visits K b (max r M)
  have he : 1 / (((max r M : ℕ):ℝ)+1) < ε :=
    lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.succ_le_succ (le_max_left r M))) hr
  exact ⟨(stage b (max r M + 1)).1,
    (le_max_right _ _).trans hN.le, (sub_lt_sub_left he 1).trans hv⟩

/-- Radius one and the effective upper-endpoint conclusion, without a random
polynomial theorem or a Fourier hypothesis. -/
theorem word_spec (b : Prefix L) (K : Type*) [Field K] [CharZero K] :
    (∀ i < b.1, word b i = read b i) ∧ (series (word b)).radius = 1 ∧
      limsup (rate K (word b)) atTop = 1 :=
  ⟨word_prefix b, series_radius (word b), word_limsup K b⟩

end TaylorGalois.Alphabet.Upper
