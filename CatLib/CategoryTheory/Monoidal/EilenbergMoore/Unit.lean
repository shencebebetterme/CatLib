/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:49:55 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.EilenbergMoore.Projection
public import CatLib.CategoryTheory.Monoidal.EilenbergMoore.Associator

/-! # The free algebra on the tensor unit -/

@[expose] public section
noncomputable section
namespace CatLib.MonoidalEM
open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal Limits
variable {C : Type*} [Category* C] [MonoidalCategory C] {T : Monad C} [IsMonoidalMonad T]
set_option maxHeartbeats 500000
variable [HasReflexiveCoequalizers C] [Monad.PreservesColimitOfIsReflexivePair T.toFunctor]
attribute [local instance] has preserves
variable [Polyad.TensorExact C]
attribute [local instance] Polyad.TensorExact.left Polyad.TensorExact.right
variable [InvertibleStrength T]
attribute [local instance] InvertibleStrength.left InvertibleStrength.right
attribute [local instance] left_iso right_iso
set_option backward.isDefEq.respectTransparency false
variable (A : T.Algebra)

omit [Polyad.TensorExact C] [InvertibleStrength T] in
theorem left_action (X : C) :
    μ T.toFunctor X A.A ≫ T.map (leftMap X A) ≫ (prod (T.free.obj X) A).a =
      (T.obj X ◁ A.a) ≫ q (T.free.obj X) A := by
  unfold leftMap
  erw [T.map_comp,assoc,← μ_natural_left_assoc,← universal (T.free.obj X) A,whiskerRight_comp_tensorHom_assoc,
    Monad.free_obj_a,T.right_unit,id_tensorHom]

def leftUnit : prod (T.free.obj (𝟙_ C)) A ≅ A :=
  (Monad.Algebra.isoMk (asIso ((λ_ A.A).inv ≫ leftMap (𝟙_ C) A)) (by
    change T.map ((λ_ A.A).inv ≫ _) ≫ _ = A.a ≫ (λ_ A.A).inv ≫ _
    erw [T.map_comp,assoc,← left_unitality_inv_assoc,left_action,
      leftUnitor_inv_naturality_assoc,← IsMonoidalMonad.one]
    unfold leftMap
    erw [whisker_exchange_assoc])).symm

@[reassoc] theorem leftUnit_eq :
    leftMap (𝟙_ C) A ≫ (leftUnit A).hom.f = (λ_ A.A).hom := by
  apply (cancel_epi (λ_ A.A).inv).mp
  rw [← assoc,Iso.inv_hom_id]
  change (leftUnit A).inv.f ≫ _ = _
  rw [← Monad.Algebra.comp_f,Iso.inv_hom_id,Monad.Algebra.id_f]

omit [Polyad.TensorExact C] [InvertibleStrength T] in
theorem right_action (X : C) :
    μ T.toFunctor A.A X ≫ T.map (rightMap X A) ≫ (prod A (T.free.obj X)).a =
      (A.a ▷ T.obj X) ≫ q A (T.free.obj X) := by
  unfold rightMap
  erw [T.map_comp,assoc,← μ_natural_right_assoc,← universal A (T.free.obj X),whiskerLeft_comp_tensorHom_assoc,
    Monad.free_obj_a,T.right_unit,tensorHom_id]

def rightUnit : prod A (T.free.obj (𝟙_ C)) ≅ A :=
  (Monad.Algebra.isoMk (asIso ((ρ_ A.A).inv ≫ rightMap (𝟙_ C) A)) (by
    change T.map ((ρ_ A.A).inv ≫ _) ≫ _ = A.a ≫ (ρ_ A.A).inv ≫ _
    erw [T.map_comp,assoc,← right_unitality_inv_assoc,right_action,
      rightUnitor_inv_naturality_assoc,← IsMonoidalMonad.one]
    unfold rightMap
    erw [← whisker_exchange_assoc])).symm

@[reassoc] theorem rightUnit_eq :
    rightMap (𝟙_ C) A ≫ (rightUnit A).hom.f = (ρ_ A.A).hom := by
  apply (cancel_epi (ρ_ A.A).inv).mp
  rw [← assoc,Iso.inv_hom_id]
  change (rightUnit A).inv.f ≫ _ = _
  rw [← Monad.Algebra.comp_f,Iso.inv_hom_id,Monad.Algebra.id_f]

end CatLib.MonoidalEM
