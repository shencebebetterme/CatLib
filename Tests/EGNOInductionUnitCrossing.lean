/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:17:00 +08:00
-/
import CatLib.FusionCategory.Center.InductionUnitCrossing

open CategoryTheory MonoidalCategory MonoidalOpposite Limits CatLib
open CatLib.HopfBimodule CatLib.InternalHochschild
open scoped MonoidalLeftAction
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] MultifusionCategory.reverseTensor
  DeligneTensorProduct.multifusionProductCategory multifusionAction multifusionLinearModule
  Abelian.hasFiniteBiproducts FiniteAbelianCategory.finite_simples Fintype.ofFinite

universe u
variable (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
  (C : Type (u+1)) [Category.{u} C] [FusionCategory k C]

local notation "T" => DeligneTensorProduct.ofMultifusionMatrix k C Cᴹᵒᵖ
local notation "U" => 𝟙_ C

-- Specialize simultaneously to the sum in 9.2.1 and the induction of 9.2.2.
example : (⨁ internalHomSummand k (T) (U) (U)) ⊙ₗ (U) ≅
    ((FusionCenter.inductionAdjunction (C := C) k).1.obj (U)).1 :=
  inductionUnitComparison (T) (multifusionRegularEnvelopingAction k C)
    (multifusionEnvelopingInternalHom k C (U)) (FusionCenter.inductionAdjunction k).2

example (Y : C) := inductionUnit_crossing (T) (multifusionRegularEnvelopingAction k C)
    (multifusionEnvelopingInternalHom k C (U)) (FusionCenter.inductionAdjunction k).2 Y

#print axioms unitHomFunctor
#print axioms unitHomAdjunction
#print axioms unitRankOneHom
#print axioms unitRankOne_multiplicity
#print axioms unitRankOneCenterIso
#print axioms unitRankOneBimoduleIso
#print axioms tensorCrossing_regular
#print axioms inductionUnitComparison
#print axioms inductionUnit_crossing
