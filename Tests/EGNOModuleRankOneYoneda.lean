/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:51:06 +08:00
-/
import CatLib.TensorCategory.Module.RankOneYoneda

/-! EGNO 7.12.28. The Yoneda bijection via a right module adjoint of an orbit. -/

noncomputable section
open CategoryTheory MonoidalCategory MonoidalOpposite CatLib
open CatLib.DualModuleCategory

variable {k : Type*} [Field k] {C M : Type*}
    [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C]
    [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k]
    {X : M} {H : RightExactModuleFunctor C M C k}
    (d : RightExactModuleFunctor.AdjunctionData (orbitModuleFunctor (C := C) k X) H)
    (Z : M)

example (Y : M) : ModuleInternalHom C X Y (H.obj.toFunctor.obj Y) :=
  orbitRightInternalHom d Y

example (F G : DualModuleCategory C M k) (a : rankOne H Z ⟶ F) (b : F ⟶ G) :
    rankOneHomEquiv d Z G (a ≫ b) = rankOneHomEquiv d Z F a ≫ b.unmop.hom.hom.app X :=
  rankOneHomEquiv_naturality d Z a b

example [RigidCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [FiniteAbelianCategory k C] (exactM : IsExactModuleAction C M)
    (F : DualModuleCategory C M k) :
    (rankOne (orbitRightAdjointData k exactM X).1 Z ⟶ F) ≃
      (Z ⟶ F.unmop.obj.toFunctor.obj X) :=
  rankOneHomEquiv (orbitRightAdjointData k exactM X).2 Z F

#check orbitRightInternalHom
#check rankOneHomEquiv
#check rankOneHomEquiv_naturality
#check rankOneHomEquiv_symm_naturality
#check orbitRightAdjointData
#print axioms orbitRightInternalHom
#print axioms rankOneMate_naturality
#print axioms rankOneHomEquiv
#print axioms rankOneHomEquiv_apply
#print axioms rankOneHomEquiv_naturality
#print axioms rankOneHomEquiv_symm_naturality
#print axioms orbitRightAdjointData
