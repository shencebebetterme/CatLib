/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:41:38 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PrimeDeequivariantization
public import CatLib.FusionCategory.NondegenerateImage
public import CatLib.TensorCategory.Crossed.Support

/-! # Monodromy with a free module over a transparent algebra -/

@[expose] public section
noncomputable section
namespace CatLib.RightModules
open CategoryTheory Limits MonoidalCategory Category BraidedCategory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1100000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    {A : C} [MonObj A] [IsCommMonObj A] [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
    (tr : ∀ X : C, Centralizes X A)
local notation "T" => rightModuleMonad A

/-- Under the free base-change isomorphism, monodromy is computed on carriers. -/
theorem free_centralizes_iff (X : C) (M : RightModules A) :
    letI := braidedOfTransparent A tr
    Centralizes ((T).free.obj X) M ↔ Centralizes X M.A := by
  let := braidedOfTransparent A tr
  let J := (T).free
  let U := (T).forget
  let a := U.mapIso (freeTensorIso A X M)
  have eq : a.hom ≫ U.map (doubleBraiding (J.obj X) M).hom =
      (doubleBraiding X M.A).hom ≫ a.hom := by
    change (freeTensorIso A X M).hom.f ≫
      ((β_ (J.obj X) M).hom ≫ (β_ M (J.obj X)).hom).f =
        ((β_ X M.A).hom ≫ (β_ M.A X).hom) ≫ (freeTensorIso A X M).hom.f
    rw [freeTensorIso_hom,Monad.Algebra.comp_f,assoc,quotient_braiding_of_transparent_assoc,
      quotient_braiding_of_transparent]
    erw [braiding_naturality_left_assoc,braiding_naturality_right_assoc,assoc]
    rfl
  constructor
  · intro h
    rw [Centralizes] at h ⊢
    rw [h,U.map_id,comp_id] at eq
    apply (cancel_mono a.hom).mp
    rw [id_comp]
    exact eq.symm
  intro h
  rw [Centralizes] at h ⊢
  apply U.map_injective
  apply (cancel_epi a.hom).mp
  rw [eq,h,U.map_id,id_comp,comp_id]

end CatLib.RightModules
