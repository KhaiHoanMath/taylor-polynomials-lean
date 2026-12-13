import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import TaylorGalois.Frequency

/-!
# The logarithmic Mittag--Leffler exceptional-set bound

The two prime-free parts are defined by removing the complete 2-primary
part, and then the complete 3-primary part. The proof counts the possible
power exponents of the odd member of two consecutive integers.
-/

noncomputable section
namespace TaylorGalois.Mittag
open Finset Nat Filter Topology
open scoped Classical

/-- The largest odd divisor. -/
def oddPart (u : ℕ) : ℕ := ordCompl[2] u

/-- The largest divisor coprime to six. -/
def sixPart (u : ℕ) : ℕ := ordCompl[3] (ordCompl[2] u)

theorem oddPart_pos {u : ℕ} (hu : 0 < u) : 0 < oddPart u := Nat.ordCompl_pos 2 hu.ne'

theorem sixPart_pos {u : ℕ} (hu : 0 < u) : 0 < sixPart u :=
  Nat.ordCompl_pos 3 (oddPart_pos hu).ne'

theorem sixPart_dvd (u : ℕ) : sixPart u ∣ u :=
  (Nat.ordCompl_dvd _ 3).trans (Nat.ordCompl_dvd _ 2)

theorem sixPart_coprime {u : ℕ} (hu : 0 < u) : (sixPart u).Coprime 6 := by
  rw [show 6=2*3 by decide,Nat.coprime_mul_iff_right]
  refine ⟨?_,(Nat.coprime_ordCompl Nat.prime_three (oddPart_pos hu).ne').symm⟩
  exact ((Nat.coprime_ordCompl Nat.prime_two hu.ne').symm).coprime_dvd_left
    (Nat.ordCompl_dvd _ 3)

/-- This identifies `sixPart` with the largest divisor coprime to six. -/
theorem dvd_sixPart {d u : ℕ} (hdu : d ∣ u) (hd : d.Coprime 6) : d ∣ sixPart u := by
  have hh : d.Coprime 2 ∧ d.Coprime 3 := by
    simpa only [show 6=2*3 by decide,Nat.coprime_mul_iff_right] using hd
  apply Nat.dvd_ordCompl_of_dvd_not_dvd
    (Nat.dvd_ordCompl_of_dvd_not_dvd hdu ?_) ?_
  · exact (Nat.prime_two.coprime_iff_not_dvd.mp hh.1.symm)
  · exact (Nat.prime_three.coprime_iff_not_dvd.mp hh.2.symm)

/-- The exact exceptional set from the shifted-family proposition. -/
def exceptional (m B n : ℕ) : Prop :=
  1 ≤ n ∧ (oddPart (m*n+1) ≤ B ∨ sixPart (m*n*(m*n+1)) ≤ B)

private theorem odd_representation {u B : ℕ} (hu : 0 < u) (hB : oddPart u ≤ B) :
    ∃ δ e : ℕ, 1 ≤ δ ∧ δ ≤ B ∧ u=δ*2^e := by
  refine ⟨oddPart u,u.factorization 2,oddPart_pos hu,hB,?_⟩
  exact (Nat.ordProj_mul_ordCompl_eq_self u 2).symm.trans (Nat.mul_comm _ _)

private theorem odd_member_representation {u v B : ℕ} (hu : 0 < u) (hv : 0 < v)
    (huodd : ¬ 2 ∣ u) (hB : sixPart (u*v) ≤ B) :
    ∃ δ e : ℕ, 1 ≤ δ ∧ δ ≤ B ∧ u=δ*3^e := by
  have he : ordCompl[2] u=u :=
    (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr (Or.inr huodd)
  have hd : ordCompl[3] u ∣ sixPart (u*v) := by
    simpa only [sixPart,he] using Nat.ordCompl_dvd_ordCompl_of_dvd
      (Nat.ordCompl_dvd_ordCompl_of_dvd (dvd_mul_right u v) 2) 3
  refine ⟨ordCompl[3] u,u.factorization 3,Nat.ordCompl_pos 3 hu.ne',
    (Nat.le_of_dvd (sixPart_pos (Nat.mul_pos hu hv)) hd).trans hB,?_⟩
  exact (Nat.ordProj_mul_ordCompl_eq_self u 3).symm.trans (Nat.mul_comm _ _)

/-- Each exceptional degree is represented by one bounded odd multiplier
and one binary or ternary exponent. -/
theorem exceptional_encoding {m B n : ℕ} (hm : 0 < m) (hn : exceptional m B n) :
    (∃ δ e : ℕ, 1 ≤ δ ∧ δ ≤ B ∧ m*n+1=δ*2^e) ∨
    (∃ δ e : ℕ, 1 ≤ δ ∧ δ ≤ B ∧ (m*n=δ*3^e ∨ m*n+1=δ*3^e)) := by
  have hnpos : 0 < n := hn.1
  rcases hn.2 with h | h
  · exact Or.inl (odd_representation (by positivity) h)
  · right
    by_cases he : 2 ∣ m*n
    · have ho : ¬ 2 ∣ m*n+1 := by omega
      have h' : sixPart ((m*n+1)*(m*n)) ≤ B := by simpa [mul_comm] using h
      obtain ⟨δ,e,hδ,hB,hr⟩ := odd_member_representation (by positivity)
        (Nat.mul_pos hm hnpos) ho h'
      exact ⟨δ,e,hδ,hB,Or.inr hr⟩
    · obtain ⟨δ,e,hδ,hB,hr⟩ := odd_member_representation
        (Nat.mul_pos hm hnpos) (by positivity) he h
      exact ⟨δ,e,hδ,hB,Or.inl hr⟩

private def codes (r B M : ℕ) : Finset (ℕ × ℕ) := Icc 1 B ×ˢ range (Nat.log r M+1)

private theorem codes_card (r B M : ℕ) : (codes r B M).card=B*(Nat.log r M+1) := by
  simp [codes]

private theorem code_mem {r B M δ e : ℕ} (hr : 1 < r) (hδ : 1 ≤ δ)
    (hB : δ ≤ B) (hM : δ*r^e ≤ M) : (δ,e) ∈ codes r B M := by
  have he : e ≤ Nat.log r M := Nat.le_log_of_pow_le hr
    ((Nat.le_mul_of_pos_left _ hδ).trans hM)
  simp only [codes,mem_product,mem_Icc,mem_range]
  exact ⟨⟨hδ,hB⟩,by omega⟩

/-- The exact logarithmic exceptional-count bound, with natural logarithms
to the integral bases 2 and 3. These equal the floors of the real logarithms. -/
theorem exceptional_count {m B X : ℕ} (hm : 0 < m) :
    ((Icc 1 X).filter (exceptional m B)).card ≤
      B*(1+Nat.log 2 (m*X+1))+2*B*(1+Nat.log 3 (m*X+1)) := by
  let S₂ := (codes 2 B (m*X+1)).image (fun z : ℕ×ℕ => (z.1*2^z.2-1)/m)
  let S₃ := (codes 3 B (m*X+1)).image (fun z : ℕ×ℕ => (z.1*3^z.2)/m)
  let T₃ := (codes 3 B (m*X+1)).image (fun z : ℕ×ℕ => (z.1*3^z.2-1)/m)
  have hsub : (Icc 1 X).filter (exceptional m B) ⊆ S₂ ∪ (S₃ ∪ T₃) := by
    intro n hn
    obtain ⟨hnx,he⟩ := mem_filter.mp hn
    have hnX := (mem_Icc.mp hnx).2
    rcases exceptional_encoding hm he with h | h
    · obtain ⟨δ,e,hδ,hB,hr⟩ := h
      apply mem_union_left
      apply mem_image.mpr
      refine ⟨(δ,e),code_mem (by decide) hδ hB (by nlinarith),?_⟩
      simp only
      rw [←hr,Nat.add_sub_cancel,Nat.mul_div_right _ hm]
    · obtain ⟨δ,e,hδ,hB,hr | hr⟩ := h
      · apply mem_union_right
        apply mem_union_left
        apply mem_image.mpr
        refine ⟨(δ,e),code_mem (by decide) hδ hB (by nlinarith),?_⟩
        simp only
        rw [←hr,Nat.mul_div_right _ hm]
      · apply mem_union_right
        apply mem_union_right
        apply mem_image.mpr
        refine ⟨(δ,e),code_mem (by decide) hδ hB (by nlinarith),?_⟩
        simp only
        rw [←hr,Nat.add_sub_cancel,Nat.mul_div_right _ hm]
  have h₂ : S₂.card ≤ B*(Nat.log 2 (m*X+1)+1) :=
    (Finset.card_image_le).trans_eq (codes_card _ _ _)
  have h₃ : S₃.card ≤ B*(Nat.log 3 (m*X+1)+1) :=
    (Finset.card_image_le).trans_eq (codes_card _ _ _)
  have h₃' : T₃.card ≤ B*(Nat.log 3 (m*X+1)+1) :=
    (Finset.card_image_le).trans_eq (codes_card _ _ _)
  have hcard := (card_le_card hsub).trans (card_union_le S₂ (S₃ ∪ T₃))
  have hcard' := card_union_le S₃ T₃
  nlinarith

/-- The manuscript's displayed bound, including real upper limits. -/
theorem exceptional_count_real {m B : ℕ} (hm : 0 < m) {X : ℝ} (hX : 1 ≤ X) :
    ((Icc 1 ⌊X⌋₊).filter (exceptional m B)).card ≤
      B*(1+⌊Real.log (m*X+1)/Real.log 2⌋₊)+
        2*B*(1+⌊Real.log (m*X+1)/Real.log 3⌋₊) := by
  have h (r : ℕ) (hr : 1 < r) :
      Nat.log r (m*⌊X⌋₊+1) ≤ ⌊Real.log (m*X+1)/Real.log r⌋₊ := by
    rw [←Real.natFloor_logb_natCast]
    apply Nat.floor_mono
    apply Real.logb_le_logb_of_le (by exact_mod_cast hr)
    · positivity
    · push_cast
      simpa only [add_comm] using add_le_add_right (mul_le_mul_of_nonneg_left
        (Nat.floor_le (by linarith : (0 : ℝ) ≤ X)) (Nat.cast_nonneg m)) 1
  exact (exceptional_count (B := B) (X := ⌊X⌋₊) hm).trans
    (Nat.add_le_add (Nat.mul_le_mul_left B (Nat.add_le_add_left (h 2 (by decide)) 1))
      (Nat.mul_le_mul_left (2*B) (Nat.add_le_add_left (h 3 (by decide)) 1)))

private theorem log_band_limit {m : ℕ} (hm : 0 < m) (r : ℝ) :
    Tendsto (fun n : ℕ => (1+Real.logb r ((m : ℝ)*n+1))/(n : ℝ)) atTop (𝓝 0) := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have ht : Tendsto (fun n : ℕ => (m : ℝ)*n+1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1
      ((tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).const_mul_atTop
        (by exact_mod_cast hm))
  have hl := (Real.tendsto_pow_logb_div_mul_add_atTop (b := r)
    ((m : ℝ)⁻¹) (-((m : ℝ)⁻¹)) 1 (inv_ne_zero hm')).comp ht
  have hl' : Tendsto (fun n : ℕ => Real.logb r ((m : ℝ)*n+1)/(n : ℝ)) atTop (𝓝 0) := by
    convert hl using 1
    ext n
    simp only [Function.comp_apply,pow_one]
    congr 1
    field_simp
    ring
  simpa only [add_div,zero_add] using
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).add hl'

/-- The exceptional degrees in the shifted Mittag--Leffler family have
natural density zero. No irreducibility theorem is needed for this count. -/
theorem exceptional_frequency_zero {m B : ℕ} (hm : 0 < m) :
    Tendsto (Frequency.freq {n | exceptional m B n}) atTop (𝓝 0) := by
  let U : ℕ → ℝ := fun n =>
    ((B : ℝ)*(1+Real.logb 2 ((m : ℝ)*n+1))+
      (2*B : ℝ)*(1+Real.logb 3 ((m : ℝ)*n+1)))/(n : ℝ)
  have hU : Tendsto U atTop (𝓝 0) := by
    have h := ((log_band_limit hm 2).const_mul (B : ℝ)).add
      ((log_band_limit hm 3).const_mul (2*B : ℝ))
    change Tendsto (fun n : ℕ =>
      ((B : ℝ)*(1+Real.logb 2 ((m : ℝ)*n+1))+
        (2*B : ℝ)*(1+Real.logb 3 ((m : ℝ)*n+1)))/(n : ℝ)) atTop (𝓝 0)
    simpa only [mul_div_assoc,add_div,mul_zero,zero_add] using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU
    (Eventually.of_forall fun n => by rw [Frequency.freq_eq_card]; positivity) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Frequency.freq_eq_card]
  apply div_le_div_of_nonneg_right _ (by positivity : (0 : ℝ) ≤ n)
  have hc := (Nat.cast_le (α := ℝ)).mpr (exceptional_count (m := m) (B := B) (X := n) hm)
  have hsmall : (((Icc 3 n).filter (exceptional m B)).card : ℝ) ≤
      ((Icc 1 n).filter (exceptional m B)).card := by
    exact_mod_cast card_le_card (filter_subset_filter _ (Icc_subset_Icc_left (by decide : 1 ≤ 3)))
  have h₂ := Real.natLog_le_logb (m*n+1) 2
  have h₃ := Real.natLog_le_logb (m*n+1) 3
  push_cast at hc h₂ h₃
  calc
    _ ≤ _ := hsmall
    _ ≤ _ := hc
    _ ≤ _ := by nlinarith

end TaylorGalois.Mittag
