import TaylorGalois.PermutationMergingPrimitivity
import TaylorGalois.PartitionIsolatedPrime

/-!
# From partition occurrence counts to block obstructions

A small-part gcd bound forces all selected parts longer than that bound
to occur once.  Thus the logarithmic occurrence counts used by the
random-partition estimates provide the finite candidate sets required
by the deterministic primitivity criterion.
-/

noncomputable section
set_option Elab.async false
namespace TaylorGalois.PartitionAnatomy
open TaylorGalois.PermutationMerging
open scoped Classical

theorem SmallGcdControl.distinct_mem {source : Multiset ℕ} {cutoff R : ℕ}
    (H : SmallGcdControl source cutoff R)
    (hpos : ∀ d ∈ source, 0 < d) {d e : ℕ}
    (hd : d ∈ source) (he : e ∈ source) (hne : d ≠ e)
    (hdsmall : d ≤ cutoff) (hesmall : e ≤ cutoff) : Nat.gcd d e ≤ R := by
  apply H d e (hpos d hd) hdsmall (hpos e he) hesmall
  exact (Multiset.cons_le_of_notMem (by simpa using hne)).mpr
    ⟨hd,Multiset.singleton_le.mpr he⟩

theorem count_eq_one_of_selected_small_part {source : Multiset ℕ} {cutoff R d : ℕ}
    (hpos : ∀ e ∈ source, 0 < e) (hgc : SmallGcdControl source cutoff R)
    (hd : d ∈ source) (hsmall : d ≤ cutoff) (hlarge : R < d) :
    source.count d = 1 :=
  count_eq_one_of_large_prime hpos hgc hd hsmall hlarge dvd_rfl

/-- A positive count of nondividing selected parts supplies the unique
part required by the small-block-number obstruction. -/
theorem exists_unique_nondividing_part_of_filtered_count {source : Multiset ℕ}
    {cutoff R r : ℕ} (hpos : ∀ d ∈ source, 0 < d)
    (hgc : SmallGcdControl source cutoff R) (P : ℕ → Prop)
    (hlower : ∀ d ∈ source, P d → R < d)
    (hupper : ∀ d ∈ source, P d → d ≤ cutoff)
    (hnd : ∀ d ∈ source, P d → ¬r ∣ d)
    (hcount : 0 < (source.filter P).card) :
    ∃ d : ℕ, source.count d = 1 ∧ ¬r ∣ d := by
  obtain ⟨d,hd⟩ := Multiset.card_pos_iff_exists_mem.mp hcount
  obtain ⟨hd,hPd⟩ := Multiset.mem_filter.mp hd
  exact ⟨d,count_eq_one_of_selected_small_part hpos hgc hd
    (hupper d hd hPd) (hlower d hd hPd),hnd d hd hPd⟩

/-- A multiplicity-aware count of selected source parts yields a
candidate certificate.  No information on gcds of large parts is needed. -/
theorem largePartsBlockWitness_of_filtered_count {source : Multiset ℕ}
    {M n s R : ℕ} (hpos : ∀ d ∈ source, 0 < d)
    (hgc : SmallGcdControl source (n/4) R) (P : ℕ → Prop)
    (hlower : ∀ d ∈ source, P d → R < d)
    (hupper : ∀ d ∈ source, P d → d ≤ n/4)
    (hlong : ∀ d ∈ source, P d → (R*M)*s < d)
    (hcase :
      (R < s ∧ 5 ≤ (source.filter P).card) ∨
      (4 ≤ (source.filter P).card ∧ ∀ d ∈ source, P d → ¬s ∣ d)) :
    Nonempty (LargePartsBlockWitness source M n s) := by
  let V := source.filter P
  let J := V.toFinset
  have hv (d : ℕ) (hd : d ∈ V) : d ∈ source ∧ P d := Multiset.mem_filter.mp hd
  have hone (d : ℕ) (hd : d ∈ V) : source.count d = 1 :=
    count_eq_one_of_large_prime hpos hgc (hv d hd).1
      (hupper d (hv d hd).1 (hv d hd).2)
      (hlower d (hv d hd).1 (hv d hd).2) dvd_rfl
  have hnodup : V.Nodup := by
    apply Multiset.nodup_iff_count_eq_one.mpr
    intro d hd
    change (source.filter P).count d = 1
    rw [Multiset.count_filter_of_pos (hv d hd).2]
    exact hone d hd
  have hcard : J.card = (source.filter P).card := Multiset.toFinset_card_of_nodup hnodup
  refine ⟨{
    gcdBound := R
    cutoff := n/4
    candidates := J
    dimension := by omega
    gcd_le := fun d hd e he hne hdsmall hesmall =>
      hgc.distinct_mem hpos hd he hne hdsmall hesmall
    unique := fun d hd => hone d (Multiset.mem_toFinset.mp hd)
    small := ?_
    long := ?_
    obstruction := ?_ }⟩
  · intro d hd
    obtain ⟨hd,hPd⟩ := hv d (Multiset.mem_toFinset.mp hd)
    exact hupper d hd hPd
  · intro d hd
    obtain ⟨hd,hPd⟩ := hv d (Multiset.mem_toFinset.mp hd)
    exact hlong d hd hPd
  · rcases hcase with hmiddle | hlarge
    · exact Or.inl ⟨hmiddle.1,by simpa only [hcard] using hmiddle.2⟩
    · refine Or.inr ⟨by simpa only [hcard] using hlarge.1,?_⟩
      intro d hd
      obtain ⟨hd,hPd⟩ := hv d (Multiset.mem_toFinset.mp hd)
      exact hlarge.2 d hd hPd

end TaylorGalois.PartitionAnatomy
