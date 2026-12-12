import TaylorGalois.PrescribeSelection

/-!
# From verified finite selections to an infinite sequence

The state at index n stores the coefficients through degree n+1 and
the current distinguished-root parameter. Positivity and the stage
invariant justify the next call to the selector.
-/

namespace TaylorGalois.Prescription.Effective
open Polynomial Specialization TaylorGalois.Hutchinson.Morse

abbrev Selector := ∀ (B : ℕ → Bool) (a : ℕ → ℚ) (n : ℕ) (η : ℚ),
  1 ≤ n → a 0 = 1 → a 1 = 1 → (∀ i < n+1, 0 < a i) → Stage n a → 0 < η →
    {p // StepResult B a n η p}

structure Machine where
  choose : Selector
  B : ℕ → Bool
  q : ℕ → ℕ → ℚ
  valid : ValidApprox q

structure Prefix (n : ℕ) where
  a : ℕ → ℚ
  u : ℕ
  first : a 0 = 1
  second : a 1 = 1
  pos : ∀ i < n+2, 0 < a i
  stage : Stage (n+1) a

theorem initial_stage : Stage 1 (fun _ => 1) := by
  apply (stage_iff (fun _ _ => one_pos)).mpr
  refine ⟨fun _ _ => -1,fun _ _ => -1/2,⟨?_,?_⟩,?_,?_⟩
  · intro i j
    simp [oldPoly,revP,root_iff]
  · intro i j k l _
    exact ⟨Subsingleton.elim ..,by omega⟩
  · intro i j
    have hi : i.val = 0 := by omega
    norm_num [nextPoly,revP,hi,root_iff,derivative_mul]
  · intro i j k l _
    exact ⟨Subsingleton.elim ..,by omega⟩

def initial : Prefix 0 := ⟨fun _ => 1,0,rfl,rfl,fun _ _ => one_pos,initial_stage⟩

namespace Machine
variable (m : Machine) {n : ℕ}

def cutoff (s : Prefix n) := stepBound s.a (n+2) (upperQ m.q m.valid (n+2) (by omega))

theorem cutoff_pos (s : Prefix n) : 0 < m.cutoff s := by
  obtain ⟨ε,hq,he⟩ := m.valid
  exact stepBound_pos s.pos (by omega) (upperQ_spec m.q hq he (n+2) (by omega)).1

def pick (s : Prefix n) :=
  m.choose m.B s.a (n+1) (m.cutoff s) (by omega) s.first s.second s.pos s.stage (m.cutoff_pos s)

def advance (s : Prefix n) : Prefix (n+1) :=
  let p := m.pick s
  ⟨updateAt s.a (n+1) p.val.1,p.val.2,
   (updateAt_agree 0 (by omega)).trans s.first,(updateAt_agree 1 (by omega)).trans s.second,
   fun i hi => updateAt_pos s.pos p.property.pos i (by omega),p.property.stage⟩

def run : (n : ℕ) → Prefix n
  | 0 => initial
  | n+1 => m.advance (run n)

def sequence (i : ℕ) : ℚ := (m.run (i-1)).a i

def roots (n : ℕ) : ℕ := (m.run n).u

theorem preserved (n i : ℕ) (hi : i < n+2) : (m.run (n+1)).a i = (m.run n).a i :=
  updateAt_agree i hi

theorem agree (n i : ℕ) (hi : i < n+2) : m.sequence i = (m.run n).a i := by
  induction n with
  | zero =>
    unfold sequence
    rw [show i-1=0 by omega]
  | succ n ih =>
    by_cases h : i < n+2
    · rw [m.preserved _ _ h,ih h]
    unfold sequence
    rw [show i-1=n+1 by omega]

theorem stage (n : ℕ) (hn : 1 ≤ n) : Stage n m.sequence := by
  cases n with
  | zero => omega
  | succ k => exact (stage_agree (m.agree k)).mpr (m.run k).stage

theorem agreement (n : ℕ) : ∀ i < n+3, m.sequence i =
    updateAt (m.run n).a (n+1) (m.pick (m.run n)).val.1 i :=
  m.agree (n+1)

theorem swaps (n : ℕ) : SwapsAt m.sequence (n+1) (m.roots (n+1)) := by
  have h := (m.pick (m.run n)).property.swaps
  have he : active m.sequence (n+1) (m.roots (n+1)) =
      active (m.run (n+1)).a (n+1) (m.roots (n+1)) := by
    funext i z
    cases i with
    | none => rw [active,active,old_agree (fun i hi => m.agree (n+1) i (by omega) : ∀ i < n+2, _)]
    | some i => rw [active,active,segment_agree (m.agree (n+1)) _ _ (by omega)]
  rw [SwapsAt,he]
  exact h

theorem bounds {ε : ℕ → ℝ}
    (hq : ∀ n, 2 ≤ n → ∀ k, |(m.q n k : ℝ) - ε n| ≤ ((2:ℝ)^k)⁻¹)
    (he : ∀ n, 2 ≤ n → 0 < ε n) (n : ℕ) :
    Bounds ε (n+2) m.sequence := by
  apply stepBound_spec (m.run n).pos (by omega)
    (upperQ_spec _ hq he _ (by omega)).2 (m.agree n)
  rw [m.agreement n _ (by omega),updateAt_eq]
  exact (m.pick (m.run n)).property.small

theorem swapRealization {ε : ℕ → ℝ}
    (hq : ∀ n, 2 ≤ n → ∀ k, |(m.q n k : ℝ) - ε n| ≤ ((2:ℝ)^k)⁻¹)
    (he : ∀ n, 2 ≤ n → 0 < ε n) :
    SwapRealization (indices m.B) ε m.sequence m.roots := by
  refine ⟨⟨rfl,rfl⟩,fun i => (m.run (i-1)).pos i (by omega),?_,m.stage,?_,?_,?_⟩
  · rintro (_|_|n) hd
    · omega
    · omega
    exact m.bounds hq he n
  · rintro (_|n) hn
    · omega
    exact (m.pick (m.run n)).property.free
  · rintro (_|n) hn
    · omega
    rw [trunc,segment_agree (m.agree (n+1)) 0 _ (by omega)]
    exact (m.pick (m.run n)).property.pointed
  · rintro (_|n) hn
    · omega
    exact m.swaps n

end Machine
end TaylorGalois.Prescription.Effective
