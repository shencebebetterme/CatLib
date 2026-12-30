/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 14:47:34 +08:00
-/
module

public import CatLib.FusionCategory.SubcategoryPreimage
public import CatLib.FusionCategory.Grothendieck.RulesEquiv
public import CatLib.FusionCategory.TensorClosedSimples
public import CatLib.FusionCategory.Grothendieck.EquivalentTables

/-! # Transport of fusion subcategories

A linear tensor equivalence preserves the unit and tensor multiplicities.
The induced order isomorphism is inverse image on arbitrary objects.
-/

@[expose] public section
noncomputable section
namespace CatLib.ClosedSimpleClasses
open CategoryTheory MonoidalCategory Limits
variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
    [FusionCategory k C] [FusionCategory k D]
    (E : C ≌ D) [E.functor.Additive] [E.functor.Linear k] [E.functor.Monoidal]

/-- Pullback gives an order isomorphism Sub(D) ≃o Sub(C), sending S to
the full subcategory on the X with E(X) ∈ S. -/
def comapEquivalence : ClosedSimpleClasses k D ≃o ClosedSimpleClasses k C :=
  (FusionRulesEquiv.ofEquivalence k E).subcategories

/-- The inverse order isomorphism on subcategories is the ordinary tensor pullback. -/
theorem comapEquivalence_eq_comapTensor (S : ClosedSimpleClasses k D) :
    comapEquivalence k E S = S.comapTensor E.functor := by
  apply SetLike.ext
  intro i
  let j := SimpleClass.equivOfEquivalence E i
  let e : j.rep ≅ E.functor.obj i.rep := SimpleClass.mapRepIso E.functor i
  change S.mem j ↔ S.property (E.functor.obj i.rep)
  rw [← S.simple_rep]
  exact ⟨S.property.prop_of_iso e, S.property.prop_of_iso e.symm⟩

/-- A possibly reducible X lies in E⁻¹(S) iff E(X) lies in S. -/
theorem comapEquivalence_property (S : ClosedSimpleClasses k D) (X : C) :
    (comapEquivalence k E S).property X ↔ S.property (E.functor.obj X) := by
  rw [comapEquivalence_eq_comapTensor]
  exact S.comapTensor_property E.functor X

end CatLib.ClosedSimpleClasses
