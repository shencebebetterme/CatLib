/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:29:58 +08:00
-/
module

public import CatLib.FusionCategory.Resize

/-! # Fusion models with prescribed object and morphism universes

The transported tensor structure makes the functor from the chosen
model to the original category a linear monoidal equivalence.
-/

@[expose] public section
namespace CatLib
open CategoryTheory
open scoped CatLib.LinearTransport
attribute [local instance] Abelian.hasFiniteBiproducts uliftCategory
set_option backward.isDefEq.respectTransparency false
universe u v w

/-- Choose both universes independently above that of the ground field. -/
theorem FusionCategory.exists_model_in_universes (k : Type w) [Field k]
    (C : Type*) [Category* C] [FusionCategory k C] :
    ∃ (B : Type (max u w)) (_ : Category.{max v w} B) (_ : FusionCategory k B) (e : B ≌ C),
      e.functor.Linear k ∧ Nonempty e.functor.Monoidal := by
  let := MultifusionCategory.essentiallySmall k C
  let E := (equivSmallModel.{w} C).trans (ULiftHomULiftCategory.equiv.{v,u} _)
  let e := Monoidal.equivalenceTransported E
  let := FusionCategory.ofMonoidalEquivalence k e.symm
  exact ⟨_,inferInstance,inferInstance,e.symm,inferInstance,⟨inferInstance⟩⟩

end CatLib
