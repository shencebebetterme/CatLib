/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 10:51:23 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Central.Triangle

/-! # Recovering the original central algebra from free induction -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Category
open scoped CentralMonObj
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
namespace CentralMonObj
variable {C : Type*} [Category* C] [MonoidalCategory C]
    [HasCoequalizers C]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
    (A : C) [MonObj A] [CentralMonObj A]
local notation "T" => rightModuleMonad A
local notation "J" => Monad.free (T)
open TensorFunctor Functor.LaxMonoidal
local notation "U" => Monad.forget (T)
local notation "B" => Mon.X (inducedUnitAlgebra (Monad.adj (T)))
local notation "K" => modules (Monad.adj (T))

@[reassoc] theorem quotient_rightUnitor (M : RightModules A) :
    tensorQuotient M (𝟙_ (RightModules A)) ≫ (ρ_ M).hom.f = M.a := by
  change coequalizer.π _ _ ≫ (colimMap _ ≫ coequalizer.desc _ _) ≫ 𝟙 _ = _
  rw [comp_id, ← assoc]
  change (colimit.ι _ WalkingParallelPair.one ≫ colimMap _) ≫ _ = _
  rw [ι_colimMap, assoc, coequalizer.π_desc]
  simp
  change M.A ◁ 𝟙 A ≫ M.a = M.a
  simp

@[reassoc] theorem quotient_leftUnitor (M : RightModules A) :
    tensorQuotient (𝟙_ (RightModules A)) M ≫ (λ_ M).hom.f = leftAction M.action := by
  change coequalizer.π _ _ ≫ (colimMap _ ≫ coequalizer.desc _ _) ≫ 𝟙 _ = _
  rw [comp_id, ← assoc]
  change (colimit.ι _ WalkingParallelPair.one ≫ colimMap _) ≫ _ = _
  rw [ι_colimMap, assoc, coequalizer.π_desc]
  change (𝟙 A ▷ M.A) ≫ leftAction M.action = _
  simp

theorem productMap_free (M N : RightModules A) :
    productMap (T).adj M N = tensorQuotient M N := by
  let : (T).adj.IsMonoidal := by
    let := (T).adj.leftAdjointOplaxMonoidal
    infer_instance
  rw [← forget_tensorator,Adjunction.IsMonoidal.leftAdjoint_μ (adj := (T).adj)]
  rfl

theorem recover_one : MonObj.one (X := B) = MonObj.one (X := A) := by
  let : (T).adj.IsMonoidal := by
    let := (T).adj.leftAdjointOplaxMonoidal
    infer_instance
  have z : ε (U) = MonObj.one (X := A) := by
    change MonObj.one (X := A) ≫ (𝟙 _ ≫ 𝟙 _) = _
    simp
  rw [← z]
  apply ((T).adj.homEquiv _ (𝟙_ (RightModules A))).symm.injective
  rw [Adjunction.homEquiv_counit,Adjunction.homEquiv_counit,one_counit,
    (T).adj.map_ε_comp_counit_app_unit]

variable [RigidCategory C]

theorem recover_act (M : RightModules A) : ((K).obj M).a = M.a := by
  rw [right_action,productMap_free]
  exact quotient_rightUnitor A M

theorem recover_mul : MonObj.mul (X := B) = MonObj.mul (X := A) := by
  have h := recover_act A (𝟙_ (RightModules A))
  rw [modules_act] at h
  exact h

theorem recover_crossing (X : C) :
    ((crossing (B)).β X).hom = ((crossing A).β X).hom := by
  let M := (J).obj X
  have h := left_action (T).adj M
  rw [recover_act,productMap_free] at h
  have w : ((crossing (B)).β M.A).hom ≫ M.a = ((crossing A).β M.A).hom ≫ M.a :=
    h.trans (quotient_leftUnitor A M)
  have q := congrArg (fun f => A ◁ (T).η.app X ≫ f) w
  have u : (T).η.app X ▷ A ≫ M.a = 𝟙 (X ⊗ A) := (T).right_unit X
  erw [HalfBraiding.naturality_assoc,HalfBraiding.naturality_assoc,u,comp_id,comp_id] at q
  exact q

end CentralMonObj
end CatLib
