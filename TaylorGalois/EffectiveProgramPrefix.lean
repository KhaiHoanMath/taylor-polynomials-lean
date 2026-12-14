import TaylorGalois.EffectiveProgramConverse

/-!
# Uniform partial computation of coded coefficient prefixes

A numbered coefficient machine is evaluated and decoded only at the
finitely many requested indices. The generic compiler theorem turns any
such uniform typed partial computation into ordinary machine indices.
-/

namespace TaylorGalois.Frequency.Programs.RationalGalois
open Nat.Partrec Encodable Denumerable CertificateSearch
open Polynomial Prescription Prescription.Specialization

def typedCoefficient (c : Code) (n : ℕ) : Part RationalCode :=
  (c.eval n).bind (fun m => (decode (α := RationalCode) m : Part RationalCode))

theorem typedCoefficient_partrec : Partrec₂ typedCoefficient := by
  have hd : Partrec (fun p : (Code × ℕ) × ℕ =>
      (decode (α := RationalCode) p.2 : Part RationalCode)) :=
    (Computable.decode.comp Computable.snd).ofOption
  exact Code.eval_part.bind hd.to₂

theorem typedCoefficient_eq {c : Code} {q : ℕ → RationalCode}
    (hc : ∀ n, c.eval n=Part.some (encode (q n))) (n : ℕ) :
    typedCoefficient c n=Part.some (q n) := by
  simp only [typedCoefficient,hc,Part.bind_some,Encodable.encodek,Part.coe_some]

def prefixStep (c : Code) (n : ℕ) (p : PolynomialCode) : Part PolynomialCode :=
  (typedCoefficient c n).map (fun r => p++[r])

def prefixPartial (c : Code) (n : ℕ) : Part PolynomialCode :=
  iterateWith (fun _ : Code => []) prefixStep c n

theorem prefixStep_partrec :
    Partrec (fun p : Code × (ℕ × PolynomialCode) => prefixStep p.1 p.2.1 p.2.2) := by
  have hp : Partrec (fun p : Code × (ℕ × PolynomialCode) => typedCoefficient p.1 p.2.1) :=
    typedCoefficient_partrec.comp Computable.fst (Computable.fst.comp Computable.snd)
  have ha : Primrec (fun p : (Code × (ℕ × PolynomialCode)) × RationalCode => p.1.2.2++[p.2]) :=
    Primrec.list_append.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.list_cons.comp Primrec.snd (Primrec.const []))
  exact hp.map ha.to_comp.to₂

theorem prefixPartial_partrec : Partrec₂ prefixPartial :=
  iterateWith_partrec (Computable.const []) prefixStep_partrec

theorem prefixPartial_eq {c : Code} {q : ℕ → RationalCode}
    (hc : ∀ n, c.eval n=Part.some (encode (q n))) (n : ℕ) :
    prefixPartial c n=Part.some (prefixCode q n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (prefixPartial c n).bind (prefixStep c n)=_
    rw [ih,Part.bind_some,prefixStep,typedCoefficient_eq hc]
    rfl

/-- Standard machine-code compilation for a uniform typed partial algorithm. -/
theorem exists_partial_typed_compiler {α : Type*} [Primcodable α]
    {f : Code → ℕ → Part α} (hf : Partrec₂ f) :
    ∃ compile : Code → Code, Computable compile ∧
      ∀ c n, (compile c).eval n=(f c n).map encode := by
  let g : ℕ → Part ℕ := fun n =>
    (f (ofNat Code n.unpair.1) n.unpair.2).map encode
  have hb : Partrec (fun n : ℕ => f (ofNat Code n.unpair.1) n.unpair.2) :=
    hf.comp ((Computable.ofNat Code).comp (Computable.fst.comp Primrec.unpair.to_comp))
      (Computable.snd.comp Primrec.unpair.to_comp)
  have hg : Partrec g := hb.map (Computable.encode.comp Computable.snd).to₂
  obtain ⟨k,hk⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hg)
  refine ⟨fun c => Code.curry k (encode c),
    Code.primrec₂_curry.to_comp.comp (Computable.const k) Computable.encode,?_⟩
  intro c n
  rw [Code.eval_curry,hk]
  simp [g]

end TaylorGalois.Frequency.Programs.RationalGalois
