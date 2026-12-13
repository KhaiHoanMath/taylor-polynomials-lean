/-
Copyright (c) 2026 The FLT Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The FLT Project
-/
module

public import TaylorGalois.Odlyzko.CompletedZeta.ClassRepresentatives
public import TaylorGalois.Odlyzko.CompletedZeta.FractionalShapeTheta
public import TaylorGalois.Odlyzko.Theta.TraceDualIdeal

/-! TODO: Add doc-string. -/

@[expose] public section

noncomputable section

open NumberField
open scoped nonZeroDivisors

namespace NumberField.Odlyzko

variable (K : Type*) [Field K] [NumberField K]

open Classical in
noncomputable def codifferentClass : ClassGroup (𝓞 K) :=
  ClassGroup.mk K
    (traceDualIdealUnit K
      (1 : (FractionalIdeal (𝓞 K)⁰ K)ˣ))

open Classical in
theorem mk_traceDualIdealUnit
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ClassGroup.mk K (traceDualIdealUnit K I) =
      codifferentClass K * (ClassGroup.mk K I)⁻¹ := by
  rw [codifferentClass, ← map_inv (ClassGroup.mk K), ← map_mul]
  apply congrArg (ClassGroup.mk K)
  apply Units.ext
  rw [Units.val_mul, Units.val_inv_eq_inv_val,
    coe_traceDualIdealUnit, coe_traceDualIdealUnit]
  exact FractionalIdeal.dual_eq_mul_inv ℤ ℚ
    (I : FractionalIdeal (𝓞 K)⁰ K)

open Classical in
noncomputable def traceDualClassEquiv :
    ClassGroup (𝓞 K) ≃ ClassGroup (𝓞 K) where
  toFun C := codifferentClass K * C⁻¹
  invFun C := codifferentClass K * C⁻¹
  left_inv C := by
    simp
  right_inv C := by
    simp

open Classical in
noncomputable def classGroupInvEquiv :
    ClassGroup (𝓞 K) ≃ ClassGroup (𝓞 K) where
  toFun C := C⁻¹
  invFun C := C⁻¹
  left_inv C := inv_inv C
  right_inv C := inv_inv C

open Classical in
noncomputable def traceDualInverseClassEquiv :
    ClassGroup (𝓞 K) ≃ ClassGroup (𝓞 K) :=
  (classGroupInvEquiv K).trans
    ((traceDualClassEquiv K).trans (classGroupInvEquiv K))

open Classical in
@[simp]
theorem traceDualInverseClassEquiv_apply
    (C : ClassGroup (𝓞 K)) :
    traceDualInverseClassEquiv K C =
      (traceDualClassEquiv K C⁻¹)⁻¹ :=
  rfl

open Classical in
theorem mk_traceDualIdealUnit_eq_traceDualClassEquiv
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ClassGroup.mk K (traceDualIdealUnit K I) =
      traceDualClassEquiv K (ClassGroup.mk K I) :=
  mk_traceDualIdealUnit K I

variable [IsTotallyComplex K]

end NumberField.Odlyzko
