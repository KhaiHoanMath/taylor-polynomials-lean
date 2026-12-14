import TaylorGalois.ComputablePrescriptionRun

/-!
# Coefficient search with arbitrary positive rational bounds

The verified prescription is uniform in a sequence of positive rational
minorants. All executable data use natural-number codes, and positivity
is used only to prove that the certificate search terminates.
-/

namespace TaylorGalois.Frequency.Programs.BoundedCertificateCode
open PolynomialCode Prescription.Specialization Hutchinson.Morse
open CertificateSearch CertificateCode

structure BoundInput where
  lower : ℕ → RationalCode
  positive : ∀ n, 2 ≤ n → 0 < rationalValue (lower n)

def boundCode (a : PolynomialCode) (n : ℕ) (u : RationalCode) : RationalCode :=
  ratMin u
    (ratMin (RationalCode.inv (RationalCode.pow (RationalCode.ofNat 2) (n*n)))
      (RationalCode.div (RationalCode.pow (coeff a (n-1)) 2)
        (RationalCode.mul (RationalCode.ofNat 4) (coeff a (n-2)))))

@[fun_prop] theorem boundCode_primrec {α : Type*} [Primcodable α]
    {a : α → PolynomialCode} {n : α → ℕ} {u : α → RationalCode}
    (ha : Primrec a) (hn : Primrec n) (hu : Primrec u) :
    Primrec (fun z => boundCode (a z) (n z) (u z)) := by unfold boundCode; fun_prop

private theorem boundCode_uncurried_primrec :
    Primrec (fun p : PolynomialCode × (ℕ × RationalCode) => boundCode p.1 p.2.1 p.2.2) :=
  boundCode_primrec Primrec.fst (Primrec.fst.comp Primrec.snd)
    (Primrec.snd.comp Primrec.snd)

theorem boundCode_computable {α : Type*} [Primcodable α]
    {a : α → PolynomialCode} {n : α → ℕ} {u : α → RationalCode}
    (ha : Computable a) (hn : Computable n) (hu : Computable u) :
    Computable (fun z => boundCode (a z) (n z) (u z)) :=
  Computable.comp
    (f := fun p : PolynomialCode × (ℕ × RationalCode) => boundCode p.1 p.2.1 p.2.2)
    (g := fun z => (a z,n z,u z))
    boundCode_uncurried_primrec.to_comp (ha.pair (hn.pair hu))

@[simp] theorem value_boundCode (a : PolynomialCode) (n : ℕ) (u : RationalCode) :
    rationalValue (boundCode a n u) = Prescription.Effective.stepBound (CertificateCode.read a) n (rationalValue u) := by
  simp only [boundCode, value_ratMin, RationalCode.value_inv, RationalCode.value_pow,
    RationalCode.value_ofNat, RationalCode.value_div, RationalCode.value_mul,
    Prescription.Effective.stepBound, CertificateCode.read, pow_two, Nat.cast_ofNat]

def packetSearch (b : BoundInput) (x : ℕ → Bool) (n : ℕ) (s : State) : Part Packet :=
  searchWith packetCheck (ordinary x (n+2),s.1,n+1,boundCode s.1 (n+2) (b.lower (n+2)))

def advanceState (s : State) (p : Packet) : State := (s.1++[p.1],p.2.1)

def step (b : BoundInput) (x : ℕ → Bool) (n : ℕ) (s : State) : Part State :=
  (packetSearch b x n s).map (advanceState s)

def runPartial (b : BoundInput) (x : ℕ → Bool) : ℕ → Part State :=
  Nat.rec (Part.some initialState) (fun n r => r.bind (step b x n))

structure Valid (n : ℕ) (s : State) : Prop where
  length : s.1.length=n+2
  first : CertificateCode.read s.1 0=1
  second : CertificateCode.read s.1 1=1
  pos : ∀ i<n+2, 0<CertificateCode.read s.1 i
  stage : Stage (n+1) (CertificateCode.read s.1)

theorem initialState_valid : Valid 0 initialState := by
  have he : ∀ i<2, CertificateCode.read initialState.1 i = 1 := by
    intro i hi
    interval_cases i <;> norm_num [initialState, CertificateCode.read, coeff, RationalCode.one, rationalValue]
  exact ⟨rfl, he 0 (by decide), he 1 (by decide),
    fun i hi => by rw [he i hi]; norm_num,
    (Prescription.Specialization.stage_agree he).mpr Prescription.Effective.initial_stage⟩

set_option maxHeartbeats 1000000 in
theorem packetSearch_dom (b : BoundInput) (x : ℕ → Bool) (n : ℕ) (s : State) (hs : Valid n s) :
    (packetSearch b x n s).Dom := by
  rw [packetSearch, searchWith_dom]
  have hp : 0 < rationalValue (boundCode s.1 (n+2) (b.lower (n+2))) := by
    rw [value_boundCode]
    exact Prescription.Effective.stepBound_pos hs.pos (by omega) (b.positive (n+2) (by omega))
  have h := goodTest_exists (ordinary x) s.1 (n+1) (boundCode s.1 (n+2) (b.lower (n+2))) hs.length (by omega)
    hs.pos hs.stage hp
  simpa only [packetCheck] using h

set_option maxHeartbeats 1000000 in
theorem packetSearch_result (b : BoundInput) (x : ℕ → Bool) (n : ℕ) (s : State) (hs : Valid n s)
    (p : Packet) (hp : p ∈ packetSearch b x n s) :
    Prescription.Effective.StepResult (ordinary x) (CertificateCode.read s.1) (n+1)
      (Prescription.Effective.stepBound (CertificateCode.read s.1) (n+2) (rationalValue (b.lower (n+2)))) (rationalValue p.1,p.2.1) := by
  have hc : packetCheck (ordinary x (n+2),s.1,n+1,boundCode s.1 (n+2) (b.lower (n+2))) p = true :=
    searchWith_spec packetCheck (ordinary x (n+2),s.1,n+1,boundCode s.1 (n+2) (b.lower (n+2))) hp
  dsimp only [packetCheck] at hc
  have h := goodTest_sound (ordinary x) s.1 (n+1) (boundCode s.1 (n+2) (b.lower (n+2))) p hs.length hs.pos hc
  simpa only [value_boundCode] using h

theorem advanceState_valid (b : BoundInput) (x : ℕ → Bool) (n : ℕ) (s : State) (hs : Valid n s)
    (p : Packet) (hp : p ∈ packetSearch b x n s) : Valid (n+1) (advanceState s p) := by
  have hr := packetSearch_result b x n s hs p hp
  have he : CertificateCode.read (advanceState s p).1 =
      Prescription.Effective.updateAt (CertificateCode.read s.1) (n+1) (rationalValue p.1) :=
    read_append s.1 p.1 (n+1) hs.length
  refine ⟨by simp [advanceState, hs.length, Nat.add_assoc], ?_, ?_, ?_, ?_⟩
  · rw [he, Prescription.Effective.updateAt_agree 0 (by omega)]; exact hs.first
  · rw [he, Prescription.Effective.updateAt_agree 1 (by omega)]; exact hs.second
  · intro i hi
    rw [he]
    exact Prescription.Effective.updateAt_pos hs.pos hr.pos i (by omega)
  · rw [he]; exact hr.stage

theorem runPartial_exists (b : BoundInput) (x : ℕ → Bool) (n : ℕ) : ∃ s ∈ runPartial b x n, Valid n s := by
  induction n with
  | zero => exact ⟨initialState, Part.mem_some _, initialState_valid⟩
  | succ n ih =>
    obtain ⟨s,hs,hv⟩ := ih
    obtain ⟨p,hp⟩ := Part.dom_iff_mem.mp (packetSearch_dom b x n s hv)
    refine ⟨advanceState s p, ?_, advanceState_valid b x n s hv p hp⟩
    exact Part.mem_bind_iff.mpr ⟨s,hs,(Part.mem_map_iff _).mpr ⟨p,hp,rfl⟩⟩

def run (b : BoundInput) (x : ℕ → Bool) (n : ℕ) : State :=
  (runPartial b x n).get (Part.dom_iff_mem.mpr (by obtain ⟨s,hs,-⟩ := runPartial_exists b x n; exact ⟨s,hs⟩))

theorem run_mem (b : BoundInput) (x : ℕ → Bool) (n : ℕ) : run b x n ∈ runPartial b x n := Part.get_mem _

theorem run_valid (b : BoundInput) (x : ℕ → Bool) (n : ℕ) : Valid n (run b x n) := by
  obtain ⟨s,hs,hv⟩ := runPartial_exists b x n
  exact Part.mem_unique hs (run_mem b x n) ▸ hv

def picked (b : BoundInput) (x : ℕ → Bool) (n : ℕ) : Packet :=
  (packetSearch b x n (run b x n)).get (packetSearch_dom b x n (run b x n) (run_valid b x n))

theorem picked_mem (b : BoundInput) (x : ℕ → Bool) (n : ℕ) : picked b x n ∈ packetSearch b x n (run b x n) := Part.get_mem _

theorem picked_result (b : BoundInput) (x : ℕ → Bool) (n : ℕ) :
    Prescription.Effective.StepResult (ordinary x) (CertificateCode.read (run b x n).1) (n+1)
      (Prescription.Effective.stepBound (CertificateCode.read (run b x n).1) (n+2) (rationalValue (b.lower (n+2))))
      (rationalValue (picked b x n).1,(picked b x n).2.1) :=
  packetSearch_result b x n (run b x n) (run_valid b x n) (picked b x n) (picked_mem b x n)

@[simp] theorem run_zero (b : BoundInput) (x : ℕ → Bool) : run b x 0 = initialState :=
  Part.mem_unique (run_mem b x 0) (Part.mem_some _)

theorem run_succ (b : BoundInput) (x : ℕ → Bool) (n : ℕ) :
    run b x (n+1) = advanceState (run b x n) (picked b x n) := by
  apply Part.mem_unique (run_mem b x (n+1))
  exact Part.mem_bind_iff.mpr ⟨run b x n,run_mem b x n,
    (Part.mem_map_iff _).mpr ⟨picked b x n,picked_mem b x n,rfl⟩⟩

set_option maxHeartbeats 300000 in
theorem packetSearch_partrec {α : Type*} [Primcodable α]
    {x : α → ℕ → Bool} {b : α → BoundInput}
    (hx : Computable₂ x) (hb : Computable₂ (fun a n => (b a).lower n)) :
    Partrec (fun p : α × (ℕ × State) => packetSearch (b p.1) (x p.1) p.2.1 p.2.2) := by
  have hn : Primrec (fun p : α × (ℕ × State) => p.2.1+2) := by fun_prop
  have hn' : Primrec (fun p : α × (ℕ × State) => p.2.1+1) := by fun_prop
  have ha : Primrec (fun p : α × (ℕ × State) => p.2.2.1) := by fun_prop
  have hu : Computable (fun p : α × (ℕ × State) =>
      boundCode p.2.2.1 (p.2.1+2) ((b p.1).lower (p.2.1+2))) :=
    boundCode_computable ha.to_comp hn.to_comp (Computable₂.comp (f := fun a n => (b a).lower n) hb Computable.fst hn.to_comp)
  have hinput : Computable (fun p : α × (ℕ × State) =>
      (ordinary (x p.1) (p.2.1+2),p.2.2.1,p.2.1+1,
        boundCode p.2.2.1 (p.2.1+2) ((b p.1).lower (p.2.1+2)))) :=
    ((ordinary_computable hx).comp Computable.fst hn.to_comp).pair
      (ha.to_comp.pair (hn'.to_comp.pair hu))
  change Partrec (fun p : α × (ℕ × State) =>
    searchWith packetCheck
      (ordinary (x p.1) (p.2.1+2),p.2.2.1,p.2.1+1,
        boundCode p.2.2.1 (p.2.1+2) ((b p.1).lower (p.2.1+2))))
  exact (searchWith_partrec packetCheck_primrec.to_comp).comp hinput

theorem step_partrec {α : Type*} [Primcodable α]
    {x : α → ℕ → Bool} {b : α → BoundInput}
    (hx : Computable₂ x) (hb : Computable₂ (fun a n => (b a).lower n)) :
    Partrec (fun p : α × (ℕ × State) => step (b p.1) (x p.1) p.2.1 p.2.2) := by
  have hm : Primrec (fun p : (α × (ℕ × State)) × Packet => advanceState p.1.2.2 p.2) :=
    advanceState_primrec.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd
  exact (packetSearch_partrec hx hb).map hm.to_comp.to₂

theorem runPartial_partrec {α : Type*} [Primcodable α]
    {x : α → ℕ → Bool} {b : α → BoundInput}
    (hx : Computable₂ x) (hb : Computable₂ (fun a n => (b a).lower n)) :
    Partrec₂ (fun a n => runPartial (b a) (x a) n) := by
  apply Partrec.of_eq
    (iterateWith_partrec (initial := fun _ : α => initialState)
      (step := fun a => step (b a) (x a)) (Computable.const initialState) (step_partrec hx hb))
  intro p
  rfl

theorem run_computable {α : Type*} [Primcodable α]
    {x : α → ℕ → Bool} {b : α → BoundInput}
    (hx : Computable₂ x) (hb : Computable₂ (fun a n => (b a).lower n)) :
    Computable₂ (fun a n => run (b a) (x a) n) := by
  have h : Partrec (fun p : α × ℕ => runPartial (b p.1) (x p.1) p.2) :=
    runPartial_partrec hx hb
  exact h.of_eq (fun p => Part.eq_some_iff.mpr (run_mem (b p.1) (x p.1) p.2))

/-- Exact rational coefficient codes, uniformly computable in both the
ordinary-index stream and the positive rational bounds. -/
def coefficientCode (b : BoundInput) (x : ℕ → Bool) (i : ℕ) : RationalCode :=
  coeff (run b x (i-1)).1 i

theorem coefficientCode_computable {α : Type*} [Primcodable α]
    {x : α → ℕ → Bool} {b : α → BoundInput}
    (hx : Computable₂ x) (hb : Computable₂ (fun a n => (b a).lower n)) :
    Computable₂ (fun a i => coefficientCode (b a) (x a) i) :=
  coeff_primrec.to_comp.comp
    (Computable.fst.comp ((run_computable hx hb).comp Computable.fst
      (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)).to_comp)) Computable.snd

end TaylorGalois.Frequency.Programs.BoundedCertificateCode
