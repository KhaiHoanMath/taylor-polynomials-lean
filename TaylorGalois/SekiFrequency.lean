import TaylorGalois.SekiTransfer
import TaylorGalois.CountFieldDensity
import TaylorGalois.TwoMeans

/-!
# Eventual symmetry and the Catalan frequency triple

Eventual fullness leaves only finitely many exceptions. The symmetric
and alternating labels are disjoint once the degree is sufficiently large.
-/

open Filter Topology Polynomial
open scoped Classical

namespace TaylorGalois
open Frequency

/-- A family of growing separable polynomials with eventually full Galois
image has limiting frequencies (1,0,0). -/
theorem Means.triple_of_eventually_symmetric {F : Type*} [Field F] [CharZero F]
    (f : ℕ → F[X]) (hd : ∀ᶠ n in atTop, 8 ≤ (f n).natDegree)
    (hs : ∀ᶠ n in atTop, Means.symmetric (f n)) :
    Tendsto (triple (Means.S f) (Means.A f) (Means.O f)) atTop (𝓝 (1,0,0)) := by
  apply Binomial.CountField.sqrtCount_false.triple
  · filter_upwards [hs] with n h
    exact ⟨fun _ e ↦ e, fun _ ↦ h⟩
  · filter_upwards [hs, hd] with n h hn
    obtain ⟨hsymm, halt⟩ := Means.labels (f n) hn
    exact ⟨False.elim, fun ha ↦ (hsymm.mp h).2 (halt.mp ha).2⟩
  · filter_upwards [hs] with n h
    exact fun ho ↦ ho (Or.inl h)

namespace Catalan
open Central

variable (F : Type*) [Field F] [CharZero F]

theorem triple_limit_of_eventually_symmetric_P (h : ∀ᶠ n in atTop, image (P F n) = ⊤) :
    Tendsto (triple (Means.S (P F)) (Means.A (P F)) (Means.O (P F))) atTop (𝓝 (1,0,0)) := by
  apply Means.triple_of_eventually_symmetric
  · filter_upwards [eventually_ge_atTop 8] with n hn
    rwa [natDegree_P_field]
  · filter_upwards [h, eventually_ge_atTop 1] with n hs hn
    exact ⟨separable_P_field F hn, hs⟩

theorem triple_limit_of_eventually_symmetric_Q (h : ∀ᶠ n in atTop, image (Q F n) = ⊤) :
    Tendsto (triple (Means.S (P F)) (Means.A (P F)) (Means.O (P F))) atTop (𝓝 (1,0,0)) := by
  apply triple_limit_of_eventually_symmetric_P F
  filter_upwards [h, eventually_ge_atTop 1] with n hs hn
  exact symmetric_P_of_Q F hn (separable_Q_field F hn) hs

end Catalan
end TaylorGalois
