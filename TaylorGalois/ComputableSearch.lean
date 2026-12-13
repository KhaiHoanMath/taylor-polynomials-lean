import Mathlib.Computability.PartrecCode

/-!
# Numbered-program search for finite certificates

Search through the natural-number codes of an arbitrary primcodable type.
The procedure is partial recursive, halts exactly when a certificate exists,
and returns an accepted certificate. Totality hypotheses can subsequently
turn it into a computable function without changing the search algorithm.
-/

namespace TaylorGalois.Frequency.Programs.CertificateSearch
open Encodable

variable {α β : Type*} [Primcodable α] [Primcodable β]

def trial (check : α → β → Bool) (a : α) (n : ℕ) : Option β :=
  (decode (α := β) n).bind (fun b => if check a b then some b else none)

def searchWith (check : α → β → Bool) (a : α) : Part β :=
  Nat.rfindOpt (trial check a)

theorem trial_computable {check : α → β → Bool} (hc : Computable₂ check) :
    Computable₂ (trial check) := by
  have hf : Computable (fun x : (α × ℕ) × β =>
      if check x.1.1 x.2 then some x.2 else none) :=
    (Computable.cond (hc.comp (Computable.fst.comp Computable.fst) Computable.snd)
      (Computable.option_some.comp Computable.snd) (Computable.const none)).of_eq
        (fun x => by cases check x.1.1 x.2 <;> rfl)
  exact (Computable.option_bind (Computable.decode.comp Computable.snd) hf.to₂).to₂

theorem searchWith_partrec {check : α → β → Bool} (hc : Computable₂ check) :
    Partrec (searchWith check) := Partrec.rfindOpt (trial_computable hc)

theorem mem_trial (check : α → β → Bool) (a : α) (n : ℕ) (b : β) :
    b ∈ trial check a n ↔ decode (α := β) n = some b ∧ check a b = true := by
  cases hd : decode (α := β) n with
  | none => simp [trial, hd]
  | some c =>
    by_cases hcb : c = b
    · subst c
      cases h : check a b <;> simp [trial, hd, h]
    · cases h : check a c <;> simp [trial, hd, h, hcb]

theorem searchWith_dom (check : α → β → Bool) (a : α) :
    (searchWith check a).Dom ↔ ∃ b, check a b = true := by
  rw [searchWith, Nat.rfindOpt_dom]
  constructor
  · rintro ⟨n, b, hb⟩
    exact ⟨b, ((mem_trial check a n b).mp hb).2⟩
  · rintro ⟨b, hb⟩
    exact ⟨encode b, b, (mem_trial check a (encode b) b).mpr ⟨encodek b, hb⟩⟩

theorem searchWith_spec (check : α → β → Bool) (a : α) {b : β}
    (hb : b ∈ searchWith check a) : check a b = true := by
  obtain ⟨n, hn⟩ := Nat.rfindOpt_spec hb
  exact ((mem_trial check a n b).mp hn).2

def searchTotal (check : α → β → Bool) (h : ∀ a, ∃ b, check a b = true) (a : α) : β :=
  (searchWith check a).get ((searchWith_dom check a).mpr (h a))

theorem searchTotal_spec (check : α → β → Bool) (h : ∀ a, ∃ b, check a b = true)
    (a : α) : check a (searchTotal check h a) = true :=
  searchWith_spec check a (Part.get_mem _)

theorem searchTotal_computable {check : α → β → Bool} (hc : Computable₂ check)
    (h : ∀ a, ∃ b, check a b = true) : Computable (searchTotal check h) := by
  apply (searchWith_partrec hc).of_eq
  intro a
  exact Part.eq_some_iff.mpr (Part.get_mem _)

/-- Iterating a partial-recursive state transition is partial recursive
jointly in the external input and number of steps. -/
def iterateWith (initial : α → β) (step : α → ℕ → β → Part β)
    (a : α) (n : ℕ) : Part β :=
  Nat.rec (Part.some (initial a)) (fun k r => r.bind (step a k)) n

theorem iterateWith_partrec {initial : α → β} {step : α → ℕ → β → Part β}
    (hi : Computable initial) (hs : Partrec (fun p : α × (ℕ × β) => step p.1 p.2.1 p.2.2)) :
    Partrec₂ (iterateWith initial step) :=
  (Partrec.nat_rec Computable.snd (hi.partrec.comp Computable.fst)
    (hs.comp (Computable.pair (Computable.fst.comp Computable.fst) Computable.snd)).to₂).to₂

end TaylorGalois.Frequency.Programs.CertificateSearch
