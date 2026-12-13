import TaylorGalois.ComputableCertificateChecker
import TaylorGalois.ComputableSearch
import TaylorGalois.PrescribeIteration

/-!
# A total partial-recursive coefficient construction

Unbounded search is performed only over finite certificate codes. Its
termination follows from the verified stage invariant. The resulting
sequence of rational codes is computable uniformly from a computable
Boolean stream.
-/

namespace TaylorGalois.Frequency.Programs.CertificateCode
open PolynomialCode Prescription.Specialization Hutchinson.Morse
open CertificateSearch

def ratMin (x y : RationalCode) : RationalCode :=
  bif RationalCode.leTest x y then x else y

@[simp] theorem value_ratMin (x y : RationalCode) :
    rationalValue (ratMin x y) = min (rationalValue x) (rationalValue y) := by
  by_cases h : RationalCode.leTest x y = true
  · simp [Bool.cond_eq_ite, ratMin, h, min_eq_left ((RationalCode.leTest_iff _ _).mp h)]
  · have hh : rationalValue y ≤ rationalValue x := le_of_not_ge ((RationalCode.leTest_iff _ _).not.mp h)
    simp [Bool.cond_eq_ite, ratMin, h, min_eq_right hh]

@[fun_prop] theorem ratMin_primrec {α : Type*} [Primcodable α]
    {x y : α → RationalCode} (hx : Primrec x) (hy : Primrec y) :
    Primrec (fun a => ratMin (x a) (y a)) := by unfold ratMin; fun_prop

def boundCode (a : PolynomialCode) (n : ℕ) : RationalCode :=
  ratMin ((1,0),1)
    (ratMin (RationalCode.inv (RationalCode.pow (RationalCode.ofNat 2) (n*n)))
      (RationalCode.div (RationalCode.pow (coeff a (n-1)) 2)
        (RationalCode.mul (RationalCode.ofNat 4) (coeff a (n-2)))))

@[fun_prop] theorem boundCode_primrec {α : Type*} [Primcodable α]
    {a : α → PolynomialCode} {n : α → ℕ} (ha : Primrec a) (hn : Primrec n) :
    Primrec (fun z => boundCode (a z) (n z)) := by unfold boundCode; fun_prop

@[simp] theorem value_boundCode (a : PolynomialCode) (n : ℕ) :
    rationalValue (boundCode a n) = Prescription.Effective.stepBound (read a) n (1/2) := by
  have hhalf : rationalValue ((1,0),1) = (1/2:ℚ) := by norm_num [rationalValue]
  simp only [boundCode, value_ratMin, RationalCode.value_inv, RationalCode.value_pow,
    RationalCode.value_ofNat, RationalCode.value_div, RationalCode.value_mul, hhalf,
    Prescription.Effective.stepBound, read, pow_two, Nat.cast_ofNat]

abbrev State := PolynomialCode × ℕ
abbrev Input := Bool × PolynomialCode × ℕ × RationalCode

def packetCheck (i : Input) (p : Packet) : Bool := goodTest i.1 i.2.1 i.2.2.1 i.2.2.2 p

theorem packetCheck_primrec : Primrec₂ packetCheck := by
  change Primrec (fun p : Input × Packet => goodTest p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2)
  fun_prop

def ordinary (x : ℕ → Bool) (n : ℕ) : Bool := decide (3 ≤ n) && x n

def initialState : State := ([RationalCode.one,RationalCode.one],0)

def packetSearch (x : ℕ → Bool) (n : ℕ) (s : State) : Part Packet :=
  searchWith packetCheck (ordinary x (n+2),s.1,n+1,boundCode s.1 (n+2))

def advanceState (s : State) (p : Packet) : State := (s.1++[p.1],p.2.1)

def step (x : ℕ → Bool) (n : ℕ) (s : State) : Part State :=
  (packetSearch x n s).map (advanceState s)

def runPartial (x : ℕ → Bool) : ℕ → Part State :=
  Nat.rec (Part.some initialState) (fun n r => r.bind (step x n))

structure Valid (n : ℕ) (s : State) : Prop where
  length : s.1.length=n+2
  first : read s.1 0=1
  second : read s.1 1=1
  pos : ∀ i<n+2, 0<read s.1 i
  stage : Stage (n+1) (read s.1)

theorem initialState_valid : Valid 0 initialState := by
  have he : ∀ i<2, read initialState.1 i = 1 := by
    intro i hi
    interval_cases i <;> norm_num [initialState, read, coeff, RationalCode.one, rationalValue]
  exact ⟨rfl, he 0 (by decide), he 1 (by decide),
    fun i hi => by rw [he i hi]; norm_num,
    (Prescription.Specialization.stage_agree he).mpr Prescription.Effective.initial_stage⟩

set_option maxHeartbeats 1000000 in
theorem packetSearch_dom (x : ℕ → Bool) (n : ℕ) (s : State) (hs : Valid n s) :
    (packetSearch x n s).Dom := by
  rw [packetSearch, searchWith_dom]
  have hp : 0 < rationalValue (boundCode s.1 (n+2)) := by
    rw [value_boundCode]
    exact Prescription.Effective.stepBound_pos hs.pos (by omega) (by norm_num)
  have h := goodTest_exists (ordinary x) s.1 (n+1) (boundCode s.1 (n+2)) hs.length (by omega)
    hs.pos hs.stage hp
  simpa only [packetCheck] using h

set_option maxHeartbeats 1000000 in
theorem packetSearch_result (x : ℕ → Bool) (n : ℕ) (s : State) (hs : Valid n s)
    (p : Packet) (hp : p ∈ packetSearch x n s) :
    Prescription.Effective.StepResult (ordinary x) (read s.1) (n+1)
      (Prescription.Effective.stepBound (read s.1) (n+2) (1/2)) (rationalValue p.1,p.2.1) := by
  have hc : packetCheck (ordinary x (n+2),s.1,n+1,boundCode s.1 (n+2)) p = true :=
    searchWith_spec packetCheck (ordinary x (n+2),s.1,n+1,boundCode s.1 (n+2)) hp
  dsimp only [packetCheck] at hc
  have h := goodTest_sound (ordinary x) s.1 (n+1) (boundCode s.1 (n+2)) p hs.length hs.pos hc
  simpa only [value_boundCode] using h

theorem advanceState_valid (x : ℕ → Bool) (n : ℕ) (s : State) (hs : Valid n s)
    (p : Packet) (hp : p ∈ packetSearch x n s) : Valid (n+1) (advanceState s p) := by
  have hr := packetSearch_result x n s hs p hp
  have he : read (advanceState s p).1 =
      Prescription.Effective.updateAt (read s.1) (n+1) (rationalValue p.1) :=
    read_append s.1 p.1 (n+1) hs.length
  refine ⟨by simp [advanceState, hs.length, Nat.add_assoc], ?_, ?_, ?_, ?_⟩
  · rw [he, Prescription.Effective.updateAt_agree 0 (by omega)]; exact hs.first
  · rw [he, Prescription.Effective.updateAt_agree 1 (by omega)]; exact hs.second
  · intro i hi
    rw [he]
    exact Prescription.Effective.updateAt_pos hs.pos hr.pos i (by omega)
  · rw [he]; exact hr.stage

theorem runPartial_exists (x : ℕ → Bool) (n : ℕ) : ∃ s ∈ runPartial x n, Valid n s := by
  induction n with
  | zero => exact ⟨initialState, Part.mem_some _, initialState_valid⟩
  | succ n ih =>
    obtain ⟨s,hs,hv⟩ := ih
    obtain ⟨p,hp⟩ := Part.dom_iff_mem.mp (packetSearch_dom x n s hv)
    refine ⟨advanceState s p, ?_, advanceState_valid x n s hv p hp⟩
    exact Part.mem_bind_iff.mpr ⟨s,hs,(Part.mem_map_iff _).mpr ⟨p,hp,rfl⟩⟩

def run (x : ℕ → Bool) (n : ℕ) : State :=
  (runPartial x n).get (Part.dom_iff_mem.mpr (by obtain ⟨s,hs,-⟩ := runPartial_exists x n; exact ⟨s,hs⟩))

theorem run_mem (x : ℕ → Bool) (n : ℕ) : run x n ∈ runPartial x n := Part.get_mem _

theorem run_valid (x : ℕ → Bool) (n : ℕ) : Valid n (run x n) := by
  obtain ⟨s,hs,hv⟩ := runPartial_exists x n
  exact Part.mem_unique hs (run_mem x n) ▸ hv

def picked (x : ℕ → Bool) (n : ℕ) : Packet :=
  (packetSearch x n (run x n)).get (packetSearch_dom x n (run x n) (run_valid x n))

theorem picked_mem (x : ℕ → Bool) (n : ℕ) : picked x n ∈ packetSearch x n (run x n) := Part.get_mem _

theorem picked_result (x : ℕ → Bool) (n : ℕ) :
    Prescription.Effective.StepResult (ordinary x) (read (run x n).1) (n+1)
      (Prescription.Effective.stepBound (read (run x n).1) (n+2) (1/2))
      (rationalValue (picked x n).1,(picked x n).2.1) :=
  packetSearch_result x n (run x n) (run_valid x n) (picked x n) (picked_mem x n)

@[simp] theorem run_zero (x : ℕ → Bool) : run x 0 = initialState :=
  Part.mem_unique (run_mem x 0) (Part.mem_some _)

theorem run_succ (x : ℕ → Bool) (n : ℕ) :
    run x (n+1) = advanceState (run x n) (picked x n) := by
  apply Part.mem_unique (run_mem x (n+1))
  exact Part.mem_bind_iff.mpr ⟨run x n,run_mem x n,
    (Part.mem_map_iff _).mpr ⟨picked x n,picked_mem x n,rfl⟩⟩

theorem advanceState_primrec : Primrec₂ advanceState := by
  change Primrec (fun p : State × Packet => (p.1.1++[p.2.1],p.2.2.1))
  fun_prop

theorem ordinary_computable {α : Type*} [Primcodable α] {x : α → ℕ → Bool}
    (hx : Computable₂ x) : Computable₂ (fun a n => ordinary (x a) n) :=
  Primrec.and.to_comp.comp
    (Primrec.nat_le.comp (Primrec.const 3) Primrec.snd).decide.to_comp hx

theorem packetSearch_partrec {α : Type*} [Primcodable α] {x : α → ℕ → Bool}
    (hx : Computable₂ x) :
    Partrec (fun p : α × (ℕ × State) => packetSearch (x p.1) p.2.1 p.2.2) := by
  have hn : Primrec (fun p : α × (ℕ × State) => p.2.1+2) := by fun_prop
  have hn' : Primrec (fun p : α × (ℕ × State) => p.2.1+1) := by fun_prop
  have ha : Primrec (fun p : α × (ℕ × State) => p.2.2.1) := by fun_prop
  have hb : Primrec (fun p : α × (ℕ × State) => boundCode p.2.2.1 (p.2.1+2)) := by fun_prop
  exact (searchWith_partrec packetCheck_primrec.to_comp).comp
    (((ordinary_computable hx).comp Computable.fst hn.to_comp).pair
      (ha.to_comp.pair (hn'.to_comp.pair hb.to_comp)))

theorem step_partrec {α : Type*} [Primcodable α] {x : α → ℕ → Bool}
    (hx : Computable₂ x) :
    Partrec (fun p : α × (ℕ × State) => step (x p.1) p.2.1 p.2.2) := by
  have hm : Primrec (fun p : (α × (ℕ × State)) × Packet => advanceState p.1.2.2 p.2) :=
    advanceState_primrec.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd
  exact (packetSearch_partrec hx).map hm.to_comp.to₂

theorem runPartial_partrec {α : Type*} [Primcodable α] {x : α → ℕ → Bool}
    (hx : Computable₂ x) : Partrec₂ (fun a n => runPartial (x a) n) := by
  apply Partrec.of_eq
    (iterateWith_partrec (initial := fun _ : α => initialState)
      (step := fun a => step (x a)) (Computable.const initialState) (step_partrec hx))
  intro p
  rfl

theorem run_computable {α : Type*} [Primcodable α] {x : α → ℕ → Bool}
    (hx : Computable₂ x) : Computable₂ (fun a n => run (x a) n) := by
  have h : Partrec (fun p : α × ℕ => runPartial (x p.1) p.2) := runPartial_partrec hx
  exact h.of_eq (fun p => Part.eq_some_iff.mpr (run_mem (x p.1) p.2))

/-- The exact natural-number code for the nth rational coefficient. -/
def coefficientCode (x : ℕ → Bool) (i : ℕ) : RationalCode := coeff (run x (i-1)).1 i

theorem coefficientCode_computable {α : Type*} [Primcodable α] {x : α → ℕ → Bool}
    (hx : Computable₂ x) : Computable₂ (fun a i => coefficientCode (x a) i) :=
  coeff_primrec.to_comp.comp
    (Computable.fst.comp ((run_computable hx).comp Computable.fst
      (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)).to_comp)) Computable.snd

end TaylorGalois.Frequency.Programs.CertificateCode
