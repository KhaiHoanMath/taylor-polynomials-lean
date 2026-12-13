import TaylorGalois.EffectiveProgramDensity

/-!
# Computable intervals of density cluster points

The interval prescription is compiled using natural-number arithmetic
on positive-denominator pairs.  Both endpoint approximations may converge
without a computable rate and may be unordered at finite stages.
-/

namespace TaylorGalois.Frequency.Programs

open Filter Topology

def minPairs (x y : ℕ × ℕ) : ℕ × ℕ :=
  if x.1 * y.2 ≤ y.1 * x.2 then x else y

def maxPairs (x y : ℕ × ℕ) : ℕ × ℕ :=
  if x.1 * y.2 ≤ y.1 * x.2 then y else x

theorem minPairs_primrec : Primrec₂ minPairs :=
  Primrec.ite
    (Primrec.nat_le.comp
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst)))
    Primrec.fst Primrec.snd

theorem maxPairs_primrec : Primrec₂ maxPairs :=
  Primrec.ite
    (Primrec.nat_le.comp
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst)))
    Primrec.snd Primrec.fst

theorem pairValue_le_iff (x y : ℕ × ℕ) (hx : 0 < x.2) (hy : 0 < y.2) :
    pairValue x ≤ pairValue y ↔ x.1 * y.2 ≤ y.1 * x.2 := by
  rw [pairValue, pairValue,
    div_le_div_iff₀ (by exact_mod_cast hx) (by exact_mod_cast hy)]
  exact_mod_cast Iff.rfl

theorem minPairs_pos (x y : ℕ × ℕ) (hx : 0 < x.2) (hy : 0 < y.2) :
    0 < (minPairs x y).2 := by unfold minPairs; split <;> assumption

theorem maxPairs_pos (x y : ℕ × ℕ) (hx : 0 < x.2) (hy : 0 < y.2) :
    0 < (maxPairs x y).2 := by unfold maxPairs; split <;> assumption

theorem minPairs_value (x y : ℕ × ℕ) (hx : 0 < x.2) (hy : 0 < y.2) :
    pairValue (minPairs x y) = min (pairValue x) (pairValue y) := by
  simp only [minPairs, min_def, pairValue_le_iff x y hx hy]
  split <;> rfl

theorem maxPairs_value (x y : ℕ × ℕ) (hx : 0 < x.2) (hy : 0 < y.2) :
    pairValue (maxPairs x y) = max (pairValue x) (pairValue y) := by
  simp only [maxPairs, max_def, pairValue_le_iff x y hx hy]
  split <;> rfl

/-- Interpret a positive-denominator pair in the signed rational coding. -/
def pairCode (x : ℕ × ℕ) : RationalCode := ((x.1,0),x.2-1)

theorem pairCode_primrec : Primrec pairCode :=
  (Primrec.fst.pair (Primrec.const 0)).pair
    (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1))

theorem pairCode_value (x : ℕ × ℕ) (hx : 0 < x.2) :
    rationalValue (pairCode x) = pairValue x := by
  simp only [pairCode, rationalValue, Nat.cast_zero, sub_zero, pairValue]
  norm_cast
  rw [Nat.sub_add_cancel hx]

/-- The repeated rational sampler, with denominator zero represented by
the positive-denominator code of zero. -/
def samplePair (n : ℕ) : ℕ × ℕ :=
  let p := (n.unpair.1).unpair
  if p.2 = 0 then (0,1) else p

theorem samplePair_primrec : Primrec samplePair := by
  have hp : Primrec (fun n : ℕ => (n.unpair.1).unpair) :=
    Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)
  exact Primrec.ite (Primrec.eq.comp (Primrec.snd.comp hp) (Primrec.const 0))
    (Primrec.const (0,1)) hp

theorem samplePair_pos (n : ℕ) : 0 < (samplePair n).2 := by
  dsimp only [samplePair]
  split <;> simp_all [Nat.pos_iff_ne_zero]

theorem samplePair_value (n : ℕ) : pairValue (samplePair n) = sample n := by
  simp only [samplePair, sample]
  split
  · rename_i h
    simp [pairValue, h]
  · rfl

def stagePair (p q : ℕ → RationalCode) (n : ℕ) : ℕ × ℕ :=
  maxPairs (clippedPair (p n)) (minPairs (clippedPair (q n)) (samplePair n))

theorem stagePair_computable {p q : ℕ → RationalCode} (hp : Computable p)
    (hq : Computable q) : Computable (stagePair p q) :=
  maxPairs_primrec.to_comp.comp (clippedPair_primrec.to_comp.comp hp)
    (minPairs_primrec.to_comp.comp (clippedPair_primrec.to_comp.comp hq)
      samplePair_primrec.to_comp)

theorem stagePair_pos (p q : ℕ → RationalCode) (n : ℕ) : 0 < (stagePair p q n).2 :=
  maxPairs_pos _ _ (clippedPair_pos _) (minPairs_pos _ _ (clippedPair_pos _) (samplePair_pos _))

theorem stagePair_value (p q : ℕ → RationalCode) (n : ℕ) :
    pairValue (stagePair p q n) =
      stageTarget (fun n => rationalValue (p n)) (fun n => rationalValue (q n)) n := by
  rw [stagePair, maxPairs_value _ _ (clippedPair_pos _)
    (minPairs_pos _ _ (clippedPair_pos _) (samplePair_pos _)),
    minPairs_value _ _ (clippedPair_pos _) (samplePair_pos _),
    clippedPair_value, clippedPair_value, samplePair_value]
  rfl

theorem clip_stageTarget (p q : ℕ → ℚ) (n : ℕ) :
    clip (stageTarget p q n) = stageTarget p q n := by
  have h := stageTarget_mem p q n
  have h0 : (0 : ℚ) ≤ stageTarget p q n := by exact_mod_cast h.1
  have h1 : stageTarget p q n ≤ (1 : ℚ) := by exact_mod_cast h.2
  simp only [clip, min_eq_right h1, max_eq_right h0]

def intervalCode (p q : ℕ → RationalCode) : ℕ → Bool :=
  jumpsCode (fun n => pairCode (stagePair p q (blockNat n)))

theorem intervalCode_computable {p q : ℕ → RationalCode}
    (hp : Computable p) (hq : Computable q) : Computable (intervalCode p q) :=
  jumpsCode_computable (pairCode_primrec.to_comp.comp
    ((stagePair_computable hp hq).comp blockNat_primrec.to_comp))

theorem intervalCode_eq (p q : ℕ → RationalCode) :
    intervalCode p q =
      intervalLabels (fun n => rationalValue (p n)) (fun n => rationalValue (q n)) := by
  rw [intervalCode, jumpsCode_eq]
  unfold singleLabels intervalLabels
  congr 1
  funext n
  simp only [Function.comp_apply, pairCode_value _ (stagePair_pos _ _ _),
    stagePair_value, clip_stageTarget]

/-- Any ordered pair of limit-computable endpoints in `[0,1]` is
realized as the complete cluster interval of a computable Boolean
density, without a convergence rate for either endpoint. -/
theorem exists_computable_cluster_interval {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hca : LimitComputable a) (hcb : LimitComputable b) :
    ∃ x : ℕ → Bool, Computable x ∧ ∀ t : ℝ,
      MapClusterPt t atTop (freq (labels x)) ↔ t ∈ Set.Icc a b := by
  obtain ⟨p,hp,hpa⟩ := hca
  obtain ⟨q,hq,hqb⟩ := hcb
  refine ⟨intervalCode p q, intervalCode_computable hp hq, ?_⟩
  intro t
  rw [intervalCode_eq]
  exact intervalLabels_cluster ha hab hb hpa hqb t

end TaylorGalois.Frequency.Programs
