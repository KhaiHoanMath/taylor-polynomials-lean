import TaylorGalois.PrescribeEffective

/-!
# Finite dependence of the effective construction

To determine the prefix through degree n, membership data are needed
only at indices from 3 to n. An executable precision bound for the
rational approximations is given independently at each degree.
-/

namespace TaylorGalois.Prescription.Effective
open TaylorGalois.Hutchinson.Morse

private theorem search_eq {A : Type} [Encodable A] {P Q : A → Prop}
    [hp : DecidablePred P] [hq : DecidablePred Q] (hP : ∃ x, P x) (hQ : ∃ x, Q x)
    (h : P = Q) : (search P hP).val = (search Q hQ).val := by
  subst Q
  cases Subsingleton.elim hp hq
  rfl

variable {B B' : ℕ → Bool} {q q' : ℕ → ℕ → ℚ} {n : ℕ}

private theorem select_agree (a : ℕ → ℚ) (η : ℚ) (hn : 1 ≤ n)
    (ha : ∀ i < n+1, 0 < a i) (hs : Stage n a) (hη : 0 < η)
    (hb : B (n+1) = B' (n+1)) :
    (select B a n η hn ha hs hη).val = (select B' a n η hn ha hs hη).val := by
  exact congrArg (fun p : Packet a n => (p.1,p.2.1))
    (search_eq (good_exists B hn ha hs hη) (good_exists B' hn ha hs hη)
      (by funext p;simp only [good,exceptionalIndex,indices,Set.mem_ofPred_eq,hb]))

private theorem selector_agree (a : ℕ → ℚ) {η η' : ℚ} (hn : 1 ≤ n)
    (ha : a 0 = 1) (hb : a 1 = 1) (hp : ∀ i < n+1, 0 < a i) (hs : Stage n a)
    (hη : 0 < η) (hη' : 0 < η') (he : η = η')
    (hB : 3 ≤ n+1 → B (n+1) = B' (n+1)) :
    (selector B a n η hn ha hb hp hs hη).val =
      (selector B' a n η' hn ha hb hp hs hη').val := by
  subst η'
  by_cases h : n = 1
  · simp only [selector,dif_pos h]
  simp only [selector,dif_neg h]
  exact select_agree a η hn hp hs hη (hB (by omega))

private theorem precision_exists' (h : ValidApprox q) (hn : 2 ≤ n) :
    ∃ k : ℕ, 2 * ((2 : ℚ)^k)⁻¹ < q n k := by
  obtain ⟨ε,hq,he⟩ := h
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (div_pos (he n hn) (by norm_num : (0:ℝ) < 3))
    (by norm_num : (2:ℝ)⁻¹ < 1)
  refine ⟨k,Rat.cast_lt (K := ℝ) |>.mp ?_⟩
  rw [inv_pow] at hk
  push_cast
  linarith [(abs_le.mp (hq n hn k)).1]

/-- The last precision requested for the bound at degree n. -/
def precision (q : ℕ → ℕ → ℚ) (h : ValidApprox q) (n : ℕ) (hn : 2 ≤ n) : ℕ :=
  Nat.find (precision_exists' h hn)

theorem upperQ_eq (h : ValidApprox q) (hn : 2 ≤ n) :
    upperQ q h n hn = ((2:ℚ)^precision q h n hn)⁻¹ := rfl

theorem upperQ_agree (h : ValidApprox q) (h' : ValidApprox q') (hn : 2 ≤ n)
    (hq : ∀ k ≤ precision q h n hn, q n k = q' n k) :
    upperQ q h n hn = upperQ q' h' n hn := by
  have he : precision q h n hn = precision q' h' n hn := by
    unfold precision
    exact Nat.find_congr (Nat.find_spec (precision_exists' h hn))
      (by intro k hk; rw [hq k hk])
  rw [upperQ_eq,upperQ_eq,he]

private abbrev machine (B : ℕ → Bool) (q : ℕ → ℕ → ℚ) (h : ValidApprox q) : Machine :=
  ⟨selector,B,q,h⟩

private theorem advance_agree (h : ValidApprox q) (h' : ValidApprox q') (s : Prefix n)
    (hb : 3 ≤ n+2 → B (n+2) = B' (n+2))
    (hq : ∀ k ≤ precision q h (n+2) (by omega), q (n+2) k = q' (n+2) k) :
    (machine B q h).advance s = (machine B' q' h').advance s := by
  have he : (machine B q h).cutoff s = (machine B' q' h').cutoff s :=
    congrArg (stepBound s.a (n+2)) (upperQ_agree h h' (by omega) hq)
  have hp : ((machine B q h).pick s).val = ((machine B' q' h').pick s).val :=
    selector_agree s.a (by omega) s.first s.second s.pos s.stage _ _ he hb
  dsimp only [Machine.advance]
  congr 1
  · exact congrArg (fun x => updateAt s.a (n+1) x.1) hp
  · exact congrArg Prod.snd hp

private theorem run_agree (h : ValidApprox q) (h' : ValidApprox q')
    (hb : ∀ d, 3 ≤ d → d ≤ n+1 → B d = B' d)
    (hq : ∀ d (hd : 2 ≤ d), d ≤ n+1 → ∀ k ≤ precision q h d hd, q d k = q' d k) :
    (machine B q h).run n = (machine B' q' h').run n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Machine.run,Machine.run,ih (fun d hd hd' => hb d hd (by omega))
      (fun d hd hd' => hq d hd (by omega))]
    exact advance_agree h h' _ (fun hd => hb _ hd le_rfl) (hq _ (by omega) le_rfl)

/-- Agreement of the finite answers forces agreement of the entire
coefficient prefix. This includes degrees zero and one, where the
prefix is independent of both inputs. -/
theorem coefficientsQ_local (h : ValidApprox q) (h' : ValidApprox q')
    (hb : ∀ d, 3 ≤ d → d ≤ n → B d = B' d)
    (hq : ∀ d (hd : 2 ≤ d), d ≤ n → ∀ k ≤ precision q h d hd, q d k = q' d k) :
    ∀ i ≤ n, coefficientsQ B q h i = coefficientsQ B' q' h' i := by
  intro i hi
  cases n with
  | zero =>
    obtain rfl : i = 0 := by omega
    rfl
  | succ n =>
    change (machine B q h).sequence i = (machine B' q' h').sequence i
    rw [Machine.agree _ n i (by omega),Machine.agree _ n i (by omega),run_agree h h' hb hq]

end TaylorGalois.Prescription.Effective
