/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:08:05 +08:00
-/
import CatLib.TwoCategory.Center.Monodromy
import CatLib.TwoCategory.Center.Extension
import Mathlib.Data.ZMod.Basic

open CategoryTheory CatLib.TwoCategory
open CatLib.TwoCategory.HigherCenter

namespace TestCenter

abbrev V := Multiplicative (ZMod 2 × ZMod 2)

noncomputable section

/-- The binary Heisenberg cocycle at the neutral object. -/
def heisenberg : Z₁ V (ZMod 2) where
  label := 1
  cell _ _ _ a b := a.toAdd.1 * b.toAdd.2
  left _ _ a := zero_mul _
  right _ _ a := mul_zero _
  pentagon _ _ _ _ a b c := by
    change a.toAdd.1 * b.toAdd.2 + (a.toAdd.1 + b.toAdd.1) * c.toAdd.2 =
      b.toAdd.1 * c.toAdd.2 + a.toAdd.1 * (b.toAdd.2 + c.toAdd.2)
    rw [add_mul, mul_add]
    abel

def vertical : Central (MonoidHom.id V) :=
  ⟨Multiplicative.ofAdd (0, 1), fun _ => mul_comm _ _⟩

theorem detects : commutator heisenberg vertical (Multiplicative.ofAdd (1, 0)) ≠ 0 := by
  change (1 : ZMod 2) * 1 - 0 * 0 ≠ 0
  simp

theorem distinct : IsEmpty (heisenberg ⟶ trivial heisenberg.label) :=
  distinguished _ _ _ detects

theorem noContraction : IsEmpty (Gray.Syllepsis (braiding (G := V) (K := ZMod 2))) :=
  no_syllepsis _ _ _ detects

example : (centerToEnd V (ZMod 2)).functor.obj heisenberg =
    (toEnd (MonoidHom.id V)).obj heisenberg := rfl

#print axioms detects
#print axioms distinct
#print axioms noContraction

end
end TestCenter

#print axioms toEnd_unit
#print axioms toEnd_tensor
#print axioms toEnd_isBiequivalence
#print axioms centerToEnd
#print axioms commutator_invariant
#print axioms commutator_product
#print axioms crossing
#print axioms hexagons
#print axioms coherent
#print axioms braiding
#print axioms normalized
#print axioms centralizes_iff
#print axioms transparent_iff
#print axioms no_syllepsis
