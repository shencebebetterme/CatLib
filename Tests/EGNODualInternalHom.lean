/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:53:16 +08:00
-/
import CatLib.TensorCategory.Module.DualInternalHom

/-! Clients of the two internal Hom constructions for EGNO 7.12.28. -/

open CategoryTheory MonoidalCategory MonoidalLeftAction CatLib
open scoped MonoidalLeftAction

universe u v w t

variable {D : Type u} [Category.{v} D] [MonoidalCategory D]
variable {M : Type w} [Category.{t} M] [MonoidalLeftAction D M]
variable {Z X : M} {K R : D}

section Forward

variable [HasLeftDual K] (h : ModuleInternalHom D Z X K)
variable {F F' : D} [HasRightDual F] [HasRightDual F'] (f : F ⟶ F')

example (g : (ᘁK : D) ⟶ F) :
    h.dualHomEquiv F' (g ≫ f) = h.dualHomEquiv F g ≫ f ⊵ₗ X :=
  h.dualHomEquiv_naturality f g

example (g : Z ⟶ F ⊙ₗ X) :
    (h.dualHomEquiv F').symm (g ≫ f ⊵ₗ X) = (h.dualHomEquiv F).symm g ≫ f :=
  h.dualHomEquiv_symm_naturality f g

include h in
example [RightRigidCategory D] :
    (actionRight D X ⋙ coyoneda.obj (Opposite.op Z)).CorepresentableBy (ᘁK : D) :=
  h.dualCorepresentableBy

end Forward

example [LeftRigidCategory D] [HasRightDual R]
    (h : (actionRight D X ⋙ coyoneda.obj (Opposite.op Z)).CorepresentableBy R) :
    ModuleInternalHom D Z X (Rᘁ) := ModuleInternalHom.ofCorepresentableBy h

example [RigidCategory D] (h : ModuleInternalHom D Z X K) :
    Nonempty (ModuleInternalHom D Z X K) :=
  ⟨ModuleInternalHom.ofCorepresentableBy h.dualCorepresentableBy⟩

#print axioms CatLib.ModuleInternalHom.dualHomEquiv
#print axioms CatLib.ModuleInternalHom.dualHomEquiv_naturality
#print axioms CatLib.ModuleInternalHom.dualHomEquiv_symm_naturality
#print axioms CatLib.ModuleInternalHom.dualCorepresentableBy
#print axioms CatLib.ModuleInternalHom.ofCorepresentableBy
