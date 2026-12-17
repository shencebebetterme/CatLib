/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:26:43 +08:00
-/
import CatLib.TensorCategory.Module.HopfBimoduleKernel
import CatLib.TensorCategory.Module.HopfBimoduleObject

open CategoryTheory MonoidalCategory MonoidalLeftAction CatLib CatLib.HopfBimodule

universe u v w
variable {k : Type*} [Field k] {C : Type u} {E : Type w} [Category.{v} C] [Category.{v} E]
    [FiniteTensorCategory k C] [FiniteTensorCategory k E]
    [MonoidalLeftAction E C] [LinearModuleCategory E C k]
    {H : C → E} (h : ∀ V, ModuleInternalHom E (𝟙_ C) V (H V))
    (ex : IsExactModuleAction E C) (J : C × C ⥤ E)
    (e : J ⋙ actionRight E (𝟙_ C) ≅ tensor C)

-- No choice of internal Homs or equivalence is required of a caller.
noncomputable example : FiniteTensorCategory k (Modules (internalHom (k := k) ex)) :=
  finiteTensorCategory (internalHom ex) ex J e

include ex e in
example : (freeLeft h J).IsEquivalence ∧ (freeRight h J).IsEquivalence :=
  ⟨(freeEquivalences h ex J e).1, (freeEquivalences h ex J e).2.2.1⟩

-- Diagram (7.56), including its direction.
open Functor.LaxMonoidal in
example (V W : C) :
    letI := monoidalCategory h ex J e
    letI := leftMonoidal h ex J e
    letI := rightMonoidal h ex J e
    μ (freeLeft h J) V W ≫ (HopfBimodule.ρ h J e).hom.app (V ⊗ W) =
      ((HopfBimodule.ρ h J e).hom.app V ⊗ₘ (HopfBimodule.ρ h J e).hom.app W) ≫
        μ (freeRight h J) V W := by
  let := monoidalCategory h ex J e
  let := leftMonoidal h ex J e
  let := rightMonoidal h ex J e
  have := ρ_isMonoidal h ex J e
  exact NatTrans.IsMonoidal.tensor (τ := (HopfBimodule.ρ h J e).hom) V W

noncomputable example (M : Modules h) (X Y : C) :
    (J.obj (X, ᘁY) ⟶ M.A) ≃ (X ⟶ ((HopfBimodule.kernel h ex J e).obj M).obj Y) :=
  kernelHom h ex J e M X Y

noncomputable example : (freeLeft h J).obj (dualObject h ex J e) ≅ dualRegular h :=
  dualObjectIso h ex J e

#print axioms internalHom
#print axioms freeOrbitIso
#print axioms comparisonEquivalence
#print axioms finiteTensorCategory
#print axioms freeEquivalences
#print axioms ρ_isMonoidal
#print axioms kernelHom_natural_left
#print axioms kernelHom_natural_right
#print axioms kernelRegular
#print axioms kernelProduct
#print axioms RightModules.dualOfLeft
#print axioms dualObjectIso
#print axioms isoOfDualRegular
#print axioms dualObject_invertible
#print axioms dualObjectIso_unique
