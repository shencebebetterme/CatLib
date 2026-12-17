/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:18:26 +08:00
-/
module

public import CatLib.TensorCategory.Module.HopfBimodule
public import CatLib.TensorCategory.Module.ExactActionProjectives
public import CatLib.TensorCategory.Module.MoritaSecondDual

/-! # Projectivity and injectivity of free Hopf bimodules (EGNO 7.18.8)

The internal Hom is a module functor into the regular module category.
It therefore preserves projectives. This argument works for any projective
object, over any field, without decomposing the exterior product into blocks.
-/

@[expose] public section
noncomputable section
namespace CatLib.HopfBimodule
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits ModuleInternalHom
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

universe u v w
variable {k : Type*} [Field k] {C : Type u} {E : Type w} [Category.{v} C] [Category.{v} E]
  [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k E]
  [MonoidalLeftAction E C] [LinearModuleCategory E C k]
  {H : C → E} (h : ∀ V, ModuleInternalHom E (𝟙_ C) V (H V))

include h in
/-- Internal Hom out of the unit takes projectives to projectives. -/
theorem projective_internalHom (P : C) [hp : Projective P] : Projective (H P) := by
  have pr := moduleFunctor_preservesProjectives k (regularExactModuleAction E) (moduleFunctor h)
  exact pr.projective_obj hp

variable (J : C × C ⥤ E) (e : J ⋙ actionRight E (𝟙_ C) ≅ tensor C)

/-- The underlying object of the free left section is the internal Hom. -/
def freeLeftUnderlyingIso (V : C) : J.obj (V, 𝟙_ C) ⊗ H (𝟙_ C) ≅ H V :=
  (rightModuleMonad (endAlgebra (h (𝟙_ C))).X).forget.mapIso ((freeLeftIso h J e).app V)

include h e in
/-- The free left section takes projectives to projective objects of the
ambient tensor category. -/
theorem projective_freeLeft (P : C) [Projective P] :
    Projective (J.obj (P, 𝟙_ C) ⊗ H (𝟙_ C)) :=
  Projective.of_iso (freeLeftUnderlyingIso h J e P).symm (projective_internalHom h P)

include h e in
/-- EGNO 7.18.8, in particular for a projective cover of the tensor unit. -/
theorem injective_freeLeft (P : C) [Projective P] :
    Injective (J.obj (P, 𝟙_ C) ⊗ H (𝟙_ C)) := by
  let := projective_freeLeft h J e P
  exact injective_of_projective _

end CatLib.HopfBimodule
