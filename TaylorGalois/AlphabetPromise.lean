import TaylorGalois.AlphabetZero
import Mathlib.Computability.Halting

/-!
# A promise reduction for the third frequency

The programs considered here have two fixed templates, parameterized by
a natural partial-recursion code. Each template gives a total function
of the coefficient index. Thus the non-RE statements concern an explicit
program family, with no need for a numbering of all Lean programs.
-/

namespace TaylorGalois.Alphabet
open Filter Topology Nat.Partrec

variable {L : ℕ} [NeZero L]

def converges (F : Type*) [Field F] (w : Word L) : Prop :=
  ∃ x : ℝ, Tendsto (rate F w) atTop (𝓝 x)

theorem oscillates.not_converges {F : Type*} [Field F] {w : Word L}
    (h : oscillates F w) : ¬ converges F w := by
  rintro ⟨x,hx⟩
  exact zero_ne_one (h.1.symm.trans (hx.liminf_eq.trans (hx.limsup_eq.symm.trans h.2)))

private theorem halts_iff (c : Code) :
    (c.eval 0).Dom ↔ ∃ k, (Code.evaln k c 0).isSome = true := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := Code.evaln_complete.mp (Part.get_mem h)
    exact ⟨k,Option.isSome_iff_exists.mpr ⟨_,hk⟩⟩
  · rintro ⟨k,hk⟩
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp hk
    exact (Code.evaln_sound (show x ∈ Code.evaln k c 0 from hx)).1


/-- Read the first stream until the bounded universal evaluator succeeds,
then apply the second procedure to the prefix already read. -/
def switch (x : Word L) (y : Block L → Word L) (c : Code) : Word L := fun i =>
  if h : (Code.evaln i c 0).isSome = true then
    y (cut x (Nat.find (show ∃ k, (Code.evaln k c 0).isSome = true from ⟨i,h⟩))) i
  else x i

variable (x : Word L) (y : Block L → Word L) (c : Code)

omit [NeZero L] in
theorem switch_never (h : ¬ (c.eval 0).Dom) : switch x y c = x := by
  funext i
  exact dif_neg (fun hi => h ((halts_iff c).mpr ⟨i,hi⟩))

theorem switch_halts (hy : ∀ b i, i < b.1 → y b i = read b i)
    (h : (c.eval 0).Dom) : ∃ b, switch x y c = y b := by
  have hh := (halts_iff c).mp h
  let k := Nat.find hh
  refine ⟨cut x k,?_⟩
  funext i
  unfold switch
  split
  · rfl
  · rename_i hi
    have hlt : i < k := by
      by_contra! hle
      obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp (Nat.find_spec hh)
      exact hi (Option.isSome_iff_exists.mpr
        ⟨z,Code.evaln_mono hle (show z ∈ Code.evaln k c 0 from hz)⟩)
    exact ((hy (cut x k) i hlt).trans (read_cut x hlt)).symm

/-- If x has property P and all continuations y fail it, P on the
promised stream is exactly nonhalting. -/
theorem switch_not_re (P : Word L → Prop) (hx : P x)
    (hy : ∀ b, (∀ i < b.1, y b i = read b i) ∧ ¬ P (y b)) :
    ¬ REPred (fun c => P (switch x y c)) := by
  intro h
  apply ComputablePred.halting_problem_not_re 0
  apply h.of_eq
  intro c
  constructor
  · intro hc he
    obtain ⟨b,hb⟩ := switch_halts x y c (fun b => (hy b).1) he
    rw [hb] at hc
    exact (hy b).2 hc
  · intro hc
    rwa [switch_never x y c hc]


def emptyBlock (L : ℕ) : Block L := ⟨0,Fin.elim0⟩

/-- Corollary 2.14, already on two uniformly total families indexed by
the input code. The same reductions work over every number field. -/
theorem corollary_2_14 (hL : 26 ≤ L) (h : FourPrimeEstimate L)
    (F : Type*) [Field F] [NumberField F] :
    (¬ REPred (fun c => converges F (switch (zeroWord (emptyBlock L)) (oscillatingWord hL h) c))) ∧
      ¬ REPred (fun c => ¬ converges F (switch (oscillatingWord hL h (emptyBlock L)) zeroWord c)) := by
  constructor
  · apply switch_not_re
    · exact ⟨0,(proposition_2_13 hL h _ F).2⟩
    · intro b
      obtain ⟨hb,ho⟩ := oscillatingWord_spec hL h b F
      exact ⟨hb,ho.not_converges⟩
  · apply switch_not_re _ _ (fun w => ¬ converges F w)
    · exact (oscillatingWord_spec hL h _ F).2.not_converges
    · intro b
      obtain ⟨hb,hz⟩ := proposition_2_13 hL h b F
      exact ⟨hb,fun he => he ⟨0,hz⟩⟩



/-- The program consists of a choice of template and one machine code. -/
def program (hL : 26 ≤ L) (h : FourPrimeEstimate L) : Bool × Code → Word L
  | (false,c) => switch (zeroWord (emptyBlock L)) (oscillatingWord hL h) c
  | (true,c) => switch (oscillatingWord hL h (emptyBlock L)) zeroWord c

/-- No correctness is demanded of the semidecision procedure on inputs
that fail to compute a total sequence in the alphabet. -/
def UnderPromise {α : Type} [Primcodable α] (run : α → ℕ → Part (Fin L))
    (P : Word L → Prop) : Prop :=
  ∃ R : α → Prop, REPred R ∧ ∀ a w, (∀ i, w i ∈ run a i) → (R a ↔ P w)

omit [NeZero L] in
private theorem restrict_promise {α : Type} [Primcodable α] {run : α → ℕ → Part (Fin L)}
    {P : Word L → Prop} (h : UnderPromise run P) {f : Code → α} (hf : Computable f)
    (w : Code → Word L) (hw : ∀ c i, w c i ∈ run (f c) i) :
    REPred fun c => P (w c) := by
  obtain ⟨R,hR,hP⟩ := h
  have hr : REPred fun c => R (f c) := Partrec.comp hR hf
  exact hr.of_eq fun c => hP _ _ (hw c)

/-- Transfer to any program numbering in which the two fixed templates
can be instantiated effectively. -/
theorem no_semidecision (hL : 26 ≤ L) (h : FourPrimeEstimate L)
    (F : Type*) [Field F] [NumberField F]
    {α : Type} [Primcodable α] (run : α → ℕ → Part (Fin L))
    (compile : Bool × Code → α) (hc : Computable compile)
    (hs : ∀ p i, program hL h p i ∈ run (compile p) i) :
    (¬ UnderPromise run (converges F)) ∧ (¬ UnderPromise run (fun w => ¬ converges F w)) := by
  obtain ⟨h₁,h₂⟩ := corollary_2_14 hL h F
  exact ⟨fun hr => h₁ (restrict_promise hr
      (hc.comp ((Computable.const false).pair Computable.id))
      (fun c => program hL h (false,c)) (fun c => hs (false,c))),
    fun hr => h₂ (restrict_promise hr
      (hc.comp ((Computable.const true).pair Computable.id))
      (fun c => program hL h (true,c)) (fun c => hs (true,c)))⟩

end TaylorGalois.Alphabet
