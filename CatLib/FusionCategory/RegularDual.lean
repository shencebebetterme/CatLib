/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 02:32:27 +08:00
-/
module

public import CatLib.FusionCategory.ReverseTensor
public import CatLib.TensorCategory.Module.DualLinear
public import CatLib.TensorCategory.Module.RegularDual

/-! # Fusion structure of the regular dual

The regular dual uses its given tensor product of functors and pointwise
linear structure. The equivalence `X ↦ (− ⊗ X)` identifies it with the
fusion category having the reversed tensor order.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction
variable (k : Type*) [Field k] (C : Type*) [Category* C] [FusionCategory k C]

/-- The regular dual `Fun_C(C,C)` is fusion over any field, with
composition for its tensor product and pointwise operations on morphisms. -/
@[instance_reducible] def regularDualFusion : FusionCategory k (DualModuleCategory C C k) := by
  let _ (X : C) : (actionLeft C X).Additive := inferInstanceAs (tensorLeft X).Additive
  let _ (X : C) : (actionLeft C X).Linear k := inferInstanceAs ((tensorLeft X).Linear k)
  letI := FusionCategory.reverseTensor (C := C) (k := k)
  let e := ModuleFunctor.regularDualEquivalence k C
  let : e.functor.Additive := {
    map_add := by
      intro X Y f g
      apply Quiver.Hom.unmop_inj
      apply ObjectProperty.hom_ext
      apply ModuleFunctor.Hom.ext
      ext m
      exact (tensorLeft m).map_add (f := f.unmop) (g := g.unmop) }
  let : e.functor.Linear k := {
    map_smul := by
      intro X Y f r
      apply Quiver.Hom.unmop_inj
      apply ObjectProperty.hom_ext
      apply ModuleFunctor.Hom.ext
      ext m
      exact (tensorLeft m).map_smul r f.unmop }
  letI : e.functor.Monoidal := inferInstanceAs (ModuleFunctor.regularDualEquivalence k C).functor.Monoidal
  let : e.symm.functor.Additive := e.inverse_additive
  let : e.symm.functor.Linear k := inferInstanceAs (e.inverse.Linear k)
  letI : e.symm.functor.Monoidal := e.inverseMonoidal
  exact FusionCategory.ofMonoidalEquivalence k e.symm

end CatLib
