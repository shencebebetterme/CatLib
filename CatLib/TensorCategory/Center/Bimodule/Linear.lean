/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 00:39:07 +08:00
-/
module

public import CatLib.TensorCategory.Center.Bimodule.Scalars
public import CatLib.TensorCategory.Center.Bimodule.Rigid
public import CatLib.FusionCategory.Center.Linear
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The linear braided equivalence of centers

On carriers the map underlying induction is just right tensoring
with the algebra. No extra finiteness, separability or rigidity
hypothesis is needed for linearity.
-/

@[expose] public section
noncomputable section
namespace CatLib.BimoduleCenter
open CategoryTheory Category MonoidalCategory Limits
open Frobenius.Hochschild
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [MonoidalCategory C] {A : C} [MonObj A]
  [HasCoequalizers C]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]

variable [Preadditive C] [MonoidalPreadditive C] (A)
local notation "F" => inductionFunctor A

instance inductionAdditive : (F).Additive where
  map_add {X Y} f g := by
    apply Center.ext
    apply Bimod.Hom.ext
    change ((F).map (f + g)).f.hom = ((F).map f).f.hom + ((F).map g).f.hom
    rw [map_eq, map_eq, map_eq]
    exact MonoidalPreadditive.add_whiskerRight f.f g.f

variable (k : Type*) [CommSemiring k] [Linear k C] [MonoidalLinear k C]

instance inductionLinear : (F).Linear k where
  map_smul {X Y} f r := by
    apply Center.ext
    apply Bimod.Hom.ext
    change ((F).map (r • f)).f.hom = r • ((F).map f).f.hom
    rw [map_eq, map_eq]
    exact MonoidalLinear.smul_whiskerRight r f.f A

section
variable [HasEqualizers C] [PreservesLimitsOfShape WalkingParallelPair (tensorLeft A)]
    [(tensorLeft A).ReflectsIsomorphisms]
variable [PreservesLimitsOfShape WalkingParallelPair (tensorRight A)]
    [(tensorRight A).ReflectsIsomorphisms]

/-- The linear version of Schauenburg's bimodule equivalence. -/
def linearEquivalence (m : MiddleMono A) :
    LinearBraidedEquivalence k (Center C) (Center (Modules A)) where
  equiv := (equivalence A m).equiv
  braided := braided A
  additive := inductionAdditive A
  linear := inductionLinear A k

end

/-- The linear result for a nonzero algebra in an abelian rigid
category with simple unit. -/
def nonzeroLinearEquivalence (k : Type*) [CommSemiring k]
    {C : Type*} [Category* C] [MonoidalCategory C] [Abelian C] [MonoidalPreadditive C]
    [Linear k C] [MonoidalLinear k C] [RigidCategory C] [Simple (𝟙_ C)]
    (A : C) [MonObj A] (h : ¬ IsZero A) :
    LinearBraidedEquivalence k (Center C) (Center (Modules A)) where
  equiv := (nonzeroEquivalence A h).equiv
  braided := braided A
  additive := inductionAdditive A
  linear := inductionLinear A k

end CatLib.BimoduleCenter
