/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 05:21:13 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Translation.Full
public import CatLib.CategoryTheory.Semisimple.SupportedObjects
public import CatLib.TensorCategory.Semisimple.TensorSupport
public import CatLib.CategoryTheory.Abelian.RightExactRestriction
public import CatLib.TensorCategory.Module.RestrictedTensor
public import CatLib.FusionCategory.Morita.InvertibleClasses

/-! # The one-simple bimodule of a near-integral category -/

@[expose] public section
noncomputable section
namespace CatLib.IsNearIntegralAt
open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option synthInstance.maxHeartbeats 40000
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 1024
set_option backward.isDefEq.respectTransparency false

universe u v
variable {C : Type u} [Category.{v} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {ρ : SimpleClass C} {S : ClosedSimpleClasses ℂ C} (mem : ∀ i, S.mem i ↔ i ≠ ρ)
set_option quotPrecheck false
local notation "I" => SimpleClass C
local notation "P" => simpleSupport ({ρ} : Set (SimpleClass C))
local notation "M" => (simpleSupport ({ρ} : Set (SimpleClass C))).FullSubcategory
attribute [local instance] ClosedSimpleClasses.fusionCategory


local instance projective (i : SimpleClass C) : Projective i.rep := FusionCategory.projective ℂ _

include mem in
theorem stable_left : RestrictedTensor.LeftStable S.property (P) where
  tensor {X Y} hx hy := by
    have h : IsNearIntegralAt ℂ ρ := ⟨S,mem⟩
    have t : simpleSupport {i | S.mem i} X := hx
    refine simpleSupport.tensor_of_reps (IsMultifusionCategory.semisimple (k:=ℂ) X)
      (IsMultifusionCategory.semisimple (k:=ℂ) Y) t hy ?_
    intro i hi j hj l w
    exact ((h.product_grade i j l (Nat.ne_of_gt (Module.finrank_pos_iff_exists_ne_zero.mpr w))).1
      ((mem i).mp hi)).mpr hj

include mem in
theorem stable_right : RestrictedTensor.RightStable S.property (P) where
  tensor {X Y} hx hy := by
    have h : IsNearIntegralAt ℂ ρ := ⟨S,mem⟩
    have t : simpleSupport {i | S.mem i} Y := hy
    refine simpleSupport.tensor_of_reps (IsMultifusionCategory.semisimple (k:=ℂ) X)
      (IsMultifusionCategory.semisimple (k:=ℂ) Y) hx t ?_
    intro i hi j hj l w
    exact ((h.product_grade i j l (Nat.ne_of_gt (Module.finrank_pos_iff_exists_ne_zero.mpr w))).2
      ((mem j).mp hj)).mpr hi

omit [Fintype (SimpleClass C)] in
theorem semisimple_sector (X : M) : IsFiniteSemisimple X :=
  simpleSupport.semisimple _ (IsMultifusionCategory.semisimple (k:=ℂ)) X

omit [Fintype (SimpleClass C)] in
theorem sector_exact : PreservesFiniteColimits (P).ι := by
  let (X : M) : Projective X := projective_of_semisimple (semisimple_sector (ρ:=ρ)) X
  exact (exact_of_all_projective (P).ι).2

/-- The left and right actions use the original associator. -/
def sector (mem : ∀ i, S.mem i ↔ i ≠ ρ) : FiniteSemisimpleBimoduleCategory.{u,v} ℂ S.Category S.Category := by
  let := stable_left mem
  let := stable_right mem
  let := sector_exact (ρ:=ρ)
  let := S.exactInclusion.2
  let : FiniteAbelianCategory ℂ (M) := simpleSupport.finiteAbelian _ ℂ
    (IsMultifusionCategory.semisimple (k:=ℂ))
  exact {
    carrier := M
    semisimple := semisimple_sector
    leftAt := fun m => rightExactLinear_of_fullyFaithful ℂ (P).ι _ (S.property.ι ⋙ tensorRight m.obj) (Iso.refl _)
    leftBy := fun X => rightExactLinear_of_fullyFaithful ℂ (P).ι _ ((P).ι ⋙ tensorLeft X.obj) (Iso.refl _)
    rightAt := fun m => rightExactLinear_of_fullyFaithful ℂ (P).ι _ (S.property.ι ⋙ tensorLeft m.obj) (Iso.refl _)
    rightBy := fun X => rightExactLinear_of_fullyFaithful ℂ (P).ι _ ((P).ι ⋙ tensorRight X.obj) (Iso.refl _) }

end CatLib.IsNearIntegralAt
