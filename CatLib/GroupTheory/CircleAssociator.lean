/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 17:21:38 +08:00
-/
module

public import CatLib.GroupTheory.AssociatorMap
public import CatLib.GroupTheory.UnitaryCochain

/-! # Unitary associators in third group cohomology

A nonzero class detected in H³(G,ℂˣ) is already nonzero in H³(G,U(1))
if its representative takes values on the unit circle. This implication
uses functoriality of coboundaries and works for arbitrary groups.
-/

@[expose] public section
noncomputable section
namespace CatLib
namespace IsUnitaryAssociator
variable {K : Type} [Group K] {η : K → K → K → ℂˣ} (u : IsUnitaryAssociator η)

/-- Regard η with |η| = 1 as a cochain valued in U(1). -/
def circle (a b c : K) : Circle := ⟨η a b c,mem_sphere_zero_iff_norm.mpr (u a b c)⟩

omit [Group K] in
@[simp] theorem toUnits_circle (a b c : K) : Circle.toUnits (u.circle a b c) = η a b c :=
  Units.ext rfl

/-- The pentagon holds inside U(1), hence gives a class in H³(K,U(1)). -/
theorem circleCocycle (h : IsAssociatorCocycle η) : IsAssociatorCocycle u.circle := by
  intro a b c d
  have inj : Function.Injective Circle.toUnits :=
    fun _ _ eq => Subtype.ext (congrArg Units.val eq)
  apply inj
  simp only [map_mul,toUnits_circle,h a b c d]

/-- Nonvanishing in H³(K,ℂˣ) detects a nonzero U(1) anomaly. -/
theorem circle_class_ne_zero (h : IsAssociatorCocycle η) (ne : h.cohomologyClass ≠ 0) :
    (u.circleCocycle h).cohomologyClass ≠ 0 := by
  intro eq
  have z := (u.circleCocycle h).map_class_eq_zero Circle.toUnits eq
  exact ne (by simpa only [toUnits_circle] using z)

end IsUnitaryAssociator
end CatLib
