import TaylorGalois.FrequencyTransfer
import Mathlib.Computability.Halting

/-!
# Numbered programs for frequency labels

The bounded universal evaluator supplies genuinely primitive-recursive
switching streams.  The compiler below uses the standard partial-recursion
code numbering and proves its evaluation equation.  Thus the undecidability
statements in this file concern actual machine programs, under the promise
that they return a Boolean value at every input.
-/

namespace TaylorGalois.Frequency.Programs

open Encodable Denumerable Nat.Partrec

theorem factorial_primrec : Primrec Nat.factorial := by
  have h : Primrec (Nat.rec 1 (fun n r : ℕ => (n + 1) * r)) :=
    Primrec.nat_rec₁ 1
      (Primrec.nat_mul.comp (Primrec.succ.comp Primrec.fst) Primrec.snd)
  exact h.of_eq fun n => by
    induction n with
    | zero => rfl
    | succ n ih => simp [Nat.factorial_succ, ih]

theorem blockNat_primrec : Primrec blockNat :=
  Primrec.nat_findGreatest Primrec.id
    (Primrec.nat_le.comp (factorial_primrec.comp Primrec.snd) Primrec.fst)

theorem oscillating_primrec : Primrec oscillating := by
  exact (Primrec.eq.comp
    (Primrec.fst.comp (Primrec.unpair.comp
      (blockNat_primrec.comp (Primrec.nat_sub.comp Primrec.id (Primrec.const 1)))))
    (Primrec.const 0)).not.decide

theorem full_primrec : Primrec full := Primrec.const true

theorem half_primrec : Primrec half :=
  (Primrec.nat_lt.comp
    (Primrec.nat_div.comp (Primrec.nat_sub.comp Primrec.id (Primrec.const 1))
      (Primrec.const 2))
    (Primrec.nat_div.comp Primrec.id (Primrec.const 2))).decide

/-- Run a machine for a bounded number of evaluation steps. -/
def haltingTest (c : Code) (n : ℕ) : Bool := (Code.evaln n c 0).isSome

theorem haltingTest_primrec : Primrec₂ haltingTest :=
  Primrec.option_isSome.comp
    (Code.primrec_evaln.comp ((Primrec.snd.pair Primrec.fst).pair (Primrec.const 0)))

theorem halts_iff (c : Code) :
    (c.eval 0).Dom ↔ ∃ n, haltingTest c n = true := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := Code.evaln_complete.mp (Part.get_mem h)
    exact ⟨n, Option.isSome_iff_exists.mpr ⟨_, hn⟩⟩
  · rintro ⟨n, hn⟩
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hn
    exact (Code.evaln_sound (show v ∈ Code.evaln n c 0 from hv)).1

theorem haltingTest_mono (c : Code) {m n : ℕ} (hmn : m ≤ n)
    (hm : haltingTest c m = true) : haltingTest c n = true := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hm
  exact Option.isSome_iff_exists.mpr ⟨v,
    Code.evaln_mono hmn (show v ∈ Code.evaln m c 0 from hv)⟩

/-- Switching requires only the current bounded evaluation, since success
of the evaluator persists at every larger bound. -/
def machineSwitch (x y : ℕ → Bool) (c : Code) (n : ℕ) : Bool :=
  if haltingTest c n then y n else x n

theorem machineSwitch_eq (x y : ℕ → Bool) (c : Code) :
    machineSwitch x y c = switch (haltingTest c) x y := by
  funext n
  have h : (List.range (n + 1)).any (haltingTest c) = true ↔ haltingTest c n = true := by
    constructor
    · intro h
      obtain ⟨m, hm, ht⟩ := List.any_eq_true.mp h
      exact haltingTest_mono c (Nat.le_of_lt_succ (List.mem_range.mp hm)) ht
    · intro h
      exact List.any_eq_true.mpr ⟨n, List.mem_range.mpr (Nat.lt_succ_self n), h⟩
  simp only [machineSwitch, switch, h]

theorem machineSwitch_primrec {x y : ℕ → Bool} (hx : Primrec x) (hy : Primrec y) :
    Primrec₂ (machineSwitch x y) := by
  exact (Primrec.cond haltingTest_primrec (hy.comp Primrec.snd)
    (hx.comp Primrec.snd)).of_eq fun _ => by simp [machineSwitch, Bool.cond_eq_ite]

/-- Correctness of a standard partial-recursion program for a total
Boolean stream.  The output is the standard natural-number encoding. -/
def Computes (c : Code) (x : ℕ → Bool) : Prop :=
  ∀ n, c.eval n = Part.some (encode (x n))

/-- Total computable functions into any primitively codable output type
are precisely the total functions evaluated by standard machine codes. -/
theorem computable_iff_code {α : Type*} [Primcodable α] (f : ℕ → α) :
    Computable f ↔ ∃ c : Code, ∀ n, c.eval n = Part.some (encode (f n)) := by
  constructor
  · intro hf
    have h := Computable.encode.comp hf
    obtain ⟨c, hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp h.partrec)
    exact ⟨c, fun n => congrFun hc n⟩
  · rintro ⟨c, hc⟩
    apply Computable.encode_iff.mp
    apply (Code.eval_part.comp (Computable.const c) Computable.id).of_eq_tot
    intro n
    rw [hc]
    exact Part.mem_some _

theorem computable_iff_computes (x : ℕ → Bool) :
    Computable x ↔ ∃ c : Code, Computes c x := computable_iff_code x

/-- The standard `s-m-n` construction compiles every uniformly computable
family of Boolean streams, with its full evaluation equation. -/
theorem exists_compiler {f : Code → ℕ → Bool} (hf : Computable₂ f) :
    ∃ compile : Code → Code, Computable compile ∧
      ∀ c, Computes (compile c) (f c) := by
  let g : ℕ → ℕ := fun n => encode (f (ofNat Code n.unpair.1) n.unpair.2)
  have hg : Computable g :=
    Computable.encode.comp (hf.comp
      ((Computable.ofNat Code).comp (Computable.fst.comp Primrec.unpair.to_comp))
      (Computable.snd.comp Primrec.unpair.to_comp))
  obtain ⟨k, hk⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hg.partrec)
  refine ⟨fun c => Code.curry k (encode c),
    Code.primrec₂_curry.to_comp.comp (Computable.const k) Computable.encode, ?_⟩
  intro c n
  rw [Code.eval_curry, hk]
  simp [g]

/-- No correctness is required on programs that are not total Boolean
programs, or that fail an additional promise `Q`. -/
def UnderPromise (Q P : (ℕ → Bool) → Prop) : Prop :=
  ∃ R : Code → Prop, REPred R ∧
    ∀ c x, Computes c x → Q x → (R c ↔ P x)

/-- Restriction of a semidecision procedure to a uniformly compiled,
promised family preserves recursive enumerability. -/
theorem restrict_promise {Q P : (ℕ → Bool) → Prop} (h : UnderPromise Q P)
    {f : Code → ℕ → Bool} (hf : Computable₂ f) (hQ : ∀ c, Q (f c)) :
    REPred (fun c => P (f c)) := by
  obtain ⟨compile, hc, hs⟩ := exists_compiler hf
  obtain ⟨R, hR, hP⟩ := h
  have hr : REPred (fun c => R (compile c)) := Partrec.comp hR hc
  exact hr.of_eq fun c => hP _ _ (hs c) (hQ c)

theorem convergence_switch_code (c : Code) :
    (Converges (machineSwitch oscillating full c) ↔ (c.eval 0).Dom) ∧
    (Converges (machineSwitch full oscillating c) ↔ ¬ (c.eval 0).Dom) := by
  rw [machineSwitch_eq, machineSwitch_eq]
  exact ⟨(converges_switch_iff _).trans (halts_iff c).symm,
    (converges_reverse_iff _).trans (not_congr (halts_iff c)).symm⟩

theorem endpoint_switch_code (c : Code) :
    Converges (machineSwitch half full c) ∧
    Converges (machineSwitch full half c) ∧
    (Endpoint (machineSwitch half full c) ↔ (c.eval 0).Dom) ∧
    (Endpoint (machineSwitch full half c) ↔ ¬ (c.eval 0).Dom) := by
  rw [machineSwitch_eq, machineSwitch_eq]
  exact ⟨(endpoint_switch_iff _).1, (endpoint_reverse_iff _).1,
    (endpoint_switch_iff _).2.trans (halts_iff c).symm,
    (endpoint_reverse_iff _).2.trans (not_congr (halts_iff c)).symm⟩

/-- Neither convergence nor nonconvergence of the density is
semidecidable, even under the promise of a total Boolean program. -/
theorem convergence_no_semidecision :
    (¬ UnderPromise (fun _ => True) Converges) ∧
      ¬ UnderPromise (fun _ => True) (fun x => ¬ Converges x) := by
  constructor
  · intro h
    have hr := restrict_promise h
      (machineSwitch_primrec full_primrec oscillating_primrec).to_comp (fun _ => trivial)
    exact ComputablePred.halting_problem_not_re 0
      (hr.of_eq fun c => (convergence_switch_code c).2)
  · intro h
    have hr := restrict_promise h
      (machineSwitch_primrec oscillating_primrec full_primrec).to_comp (fun _ => trivial)
    exact ComputablePred.halting_problem_not_re 0
      (hr.of_eq fun c => not_congr (convergence_switch_code c).1)

/-- Even if convergence is promised, neither membership nor
nonmembership in the endpoint set `{0,1}` is semidecidable. -/
theorem endpoint_no_semidecision :
    (¬ UnderPromise Converges Endpoint) ∧
      ¬ UnderPromise Converges (fun x => ¬ Endpoint x) := by
  constructor
  · intro h
    have hr := restrict_promise h
      (machineSwitch_primrec full_primrec half_primrec).to_comp
      (fun c => (endpoint_switch_code c).2.1)
    exact ComputablePred.halting_problem_not_re 0
      (hr.of_eq fun c => (endpoint_switch_code c).2.2.2)
  · intro h
    have hr := restrict_promise h
      (machineSwitch_primrec half_primrec full_primrec).to_comp
      (fun c => (endpoint_switch_code c).1)
    exact ComputablePred.halting_problem_not_re 0
      (hr.of_eq fun c => not_congr (endpoint_switch_code c).2.2.1)

end TaylorGalois.Frequency.Programs
