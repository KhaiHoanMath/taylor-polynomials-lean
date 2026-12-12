import TaylorGalois.CatTraceObstruction
import TaylorGalois.InertiaTrace

/-!
# No large proper block in the Catalan action

The local trace obstruction is available throughout the prime window.
Tameness at every such prime follows from the faithful action on the roots.
-/

open NumberField Polynomial MulAction
open scoped Pointwise Classical
namespace TaylorGalois.Catalan

set_option maxHeartbeats 1000000 in
/-- A proper block in the Galois action on the roots of `Q_n` has size
less than `10 ⌊log₂ n⌋` in the large-degree range. -/
theorem no_large_block {n : ℕ} (hn : 10000000 ≤ n) (hi : Irreducible (Q ℚ n))
    [Fact (((Q ℚ n).map (algebraMap ℚ (Q ℚ n).SplittingField)).Splits)]
    {B : Set ((Q ℚ n).rootSet (Q ℚ n).SplittingField)}
    (hB : IsBlock (Gal.galActionHom (Q ℚ n) (Q ℚ n).SplittingField).range B)
    (hm : 10*Nat.log 2 n ≤ B.ncard) (hsmall : B.ncard < n) : False := by
  let K := (Q ℚ n).SplittingField
  have : NumberField K := NumberField.of_module_finite ℚ K
  have : Normal ℚ K := SplittingField.instNormal (Q ℚ n)
  have : IsGalois ℚ K := isGalois_iff.mpr ⟨inferInstance,inferInstance⟩
  let hK : Fact (((Q ℚ n).map (algebraMap ℚ K)).Splits) := ⟨SplittingField.splits (Q ℚ n)⟩
  have hne : B.Nonempty := (Set.ncard_pos B.toFinite).mp (by
    have := Nat.log_pos (by decide : 1 < 2) (show 2 ≤ n by omega)
    omega)
  apply TraceProduct.obstruction (K := K) (by omega) hi hB hm hsmall
  intro p hp hl hu P hP
  have htame : ¬p ∣ Nat.card Gal(K/ℚ) := by
    intro hd
    have hdiv : Nat.card Gal(K/ℚ) ∣ Nat.card (Equiv.Perm ((Q ℚ n).rootSet K)) :=
      Subgroup.card_dvd_of_injective _ (Gal.galActionHom_injective (Q ℚ n) K)
    rw [Nat.card_perm] at hdiv
    have h := hp.dvd_factorial.mp (hd.trans hdiv)
    rw [Nat.card_eq_fintype_card,card_rootSet_eq_natDegree hi.separable hK.out,
      (Q_monic n).2] at h
    omega
  exact local_block_trace P hp hl hu hP hi B hB hne rfl htame

end TaylorGalois.Catalan
