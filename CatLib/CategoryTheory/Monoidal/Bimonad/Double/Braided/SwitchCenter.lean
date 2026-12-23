/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 18:25:41 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Braided.SwitchBraid
public import CatLib.CategoryTheory.Monoidal.CenterIsomorphism
public import CatLib.CategoryTheory.Monoidal.BraidingEquivalence

/-! # Centers and quasitriangular modules under the antipode switch -/

@[expose] public section
noncomputable section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Category
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
open BraidedCategory
set_option maxHeartbeats 550000
namespace Switch
open scoped MonObj ComonObj HopfObj
variable [BraidedCategory C] (A : C) [HopfObj A]
local notation "R" => Augmented.T (RightAlgebra.action A)
local notation "L" => Augmented.T (CentralBialg.realize (CentralBialg.ofBraided A))
open MonoidalOpposite
variable [IsIso 𝒮[A]]

abbrev center : Center (L).Algebra ⥤ Center (R).Algebra :=
  CenterOpposite.functor _ ⋙ FusionCenter.mapEquivalence (functor A)

@[instance_reducible]
def center_braided :
    letI := reverseBraiding (Center (L).Algebra)
    (center A).Braided := by
  letI := reverseBraiding (Center (L).Algebra)
  letI := CenterOpposite.braided (C := (L).Algebra)
  unfold center
  infer_instance

def centerIso := (center A).asIsomorphism

abbrev rightCenter : (Center (L).Algebraᴹᵒᵖ)ᴹᵒᵖ ⥤ Center (R).Algebra :=
  unmopFunctor _ ⋙ FusionCenter.mapEquivalence (functor A)

def rightCenterIso := (rightCenter A).asIsomorphism

variable (b : BraidedCategory (RightAlgebra.action A).T.Algebra)

@[instance_reducible]
def leftBraiding : BraidedCategory (L).Algebra :=
  letI := b
  (BraidingTransport.reverse _).symm (BraidedCategory.ofFullyFaithful (functor A))

@[instance_reducible]
def braided :
    letI := b
    letI := leftBraiding A b
    (functor A).Braided := by
  letI := b
  exact TensorGenerators.pullBraided (functor A)

abbrev direct : (L).Algebra ⥤ (R).Algebra := mopFunctor _ ⋙ functor A

@[instance_reducible]
def direct_braided :
    letI := b
    letI := leftBraiding A b
    (direct A).Braided := by
  letI := b
  letI := leftBraiding A b
  letI := braided A b
  unfold direct
  infer_instance

def directIso := (direct A).asIsomorphism

end Switch
end CatLib.Bimonad
