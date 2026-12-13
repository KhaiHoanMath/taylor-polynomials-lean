/-
Copyright (c) 2026 Constantin Kogler. All rights reserved.
Released under the BSD Zero Clause license (see LICENSE).
Adapted from ckkogler/odlyzko-poonen-lean, commit
e79540e23d591907eed55268f1ada10340d1de69, for Lean 4.33.1.
Original declarations and namespace are preserved.
-/
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic

/-!
# Products of primitive roots with coprime orders

The coprime-order formula for a product is used when two Galois-conjugate
root ratios are arranged to have the same numerator.
-/

namespace OdlyzkoPoonen

lemma primitiveRoot_mul_of_coprime {M : Type*} [CommMonoid M]
    {x y : M} {r s : ℕ} (hx : IsPrimitiveRoot x r) (hy : IsPrimitiveRoot y s)
    (hrs : r.Coprime s) : IsPrimitiveRoot (x * y) (r * s) := by
  apply IsPrimitiveRoot.iff_orderOf.mpr
  have hc : (orderOf x).Coprime (orderOf y) := by
    rwa [← hx.eq_orderOf, ← hy.eq_orderOf]
  rw [(Commute.all x y).orderOf_mul_eq_mul_orderOf_of_coprime hc,
    ← hx.eq_orderOf, ← hy.eq_orderOf]

end OdlyzkoPoonen
