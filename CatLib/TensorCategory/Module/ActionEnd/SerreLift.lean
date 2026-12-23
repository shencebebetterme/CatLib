/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 01:08:08 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.SerreTwistNaturality
public import CatLib.TensorCategory.Module.ActionEnd.SerreAssociator

/-! # Serre pairings under a second translation -/

@[expose] public section
noncomputable section
namespace CatLib.ActionEnd.Serre
open CategoryTheory MonoidalCategory MonoidalLeftAction Category ModuleInternalHom
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
variable {k : Type*} [Field k] {C M : Type*} [Category* C] [Category* M]
    [FiniteTensorCategory k C] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [FiniteAbelianCategory k M]
    {H : M → M → C} (h : ∀ m n, ModuleInternalHom C m n (H m n))
    (ex : IsExactModuleAction C M)
attribute [local instance] additiveRight

open Functor.LaxLeftLinear FusionCenter
attribute [local instance 2000] RightRigidCategory.rightDual

theorem liftPair_id (X : C) (m : M) :
    (lineator (h m) X (obj h ex m)).hom ≫ liftPair h ex X m _ (𝟙 _) =
      X ◁ trace h ex m ≫ (ρ_ X).hom := by
  rw [liftPair_def,CategoryTheory.Functor.map_id,id_comp,Iso.hom_inv_id_assoc]

theorem liftPair_precomp {X : C} {m n l : M} (g : l ⟶ n) (u : n ⟶ X ⊙ₗ obj h ex m) :
    liftPair h ex X m l (g ≫ u) = (functor (h m)).map g ≫ liftPair h ex X m n u := by
  rw [liftPair_def,liftPair_def,Functor.map_comp,assoc]

theorem liftPair_unit (m : M) :
    liftPair h ex (𝟙_ C) m _ (𝟙 _) = pairing h ex m _ (λₗ[C] (obj h ex m)).hom := by
  let := lax (h m)
  apply (cancel_epi (lineator (h m) (𝟙_ C) (obj h ex m)).hom).mp
  have e : (lineator (h m) (𝟙_ C) (obj h ex m)).hom ≫
      (functor (h m)).map (λₗ[C] (obj h ex m)).hom = (λ_ _).hom :=
    (μₗ_unitality (C := C) (functor (h m)) (obj h ex m)).symm
  rw [liftPair_id,← comp_id (λₗ[C] (obj h ex m)).hom,pairing_post,← assoc _ ((functor _).map _),e]
  unfold trace
  monoidal

theorem liftPair_action_assoc (X Y : C) (m : M) :
    (lineator (h m) X (Y ⊙ₗ obj h ex m)).hom ≫
      liftPair h ex (X ⊗ Y) m _ (αₗ X Y (obj h ex m)).inv =
        X ◁ liftPair h ex Y m _ (𝟙 _) := by
  let := lax (h m)
  let n := obj h ex m
  have e : (lineator (h m) (X ⊗ Y) n).hom ≫ (functor (h m)).map (αₗ X Y n).hom =
      (α_ X Y (H m n)).hom ≫ X ◁ (lineator (h m) Y n).hom ≫ (lineator (h m) X (Y ⊙ₗ n)).hom :=
    μₗ_associativity (functor (h m)) X Y n
  apply (cancel_epi ((α_ X Y (H m n)).hom ≫ X ◁ (lineator (h m) Y n).hom)).mp
  rw [← assoc,assoc (α_ _ _ _).hom,← e,assoc,← liftPair_precomp,Iso.hom_inv_id,
    liftPair_id,assoc,← whiskerLeft_comp,liftPair_id]
  monoidal

theorem liftPair_twist (X Y : C) (m : M) :
    liftPair h ex X (Y ⊙ₗ m) _ (X ⊴ₗ (twist h ex Y m).hom) =
      (source h Y m _).hom ≫
        liftPair h ex (X ⊗ (doubleDual C).obj Y) m _
          (αₗ X ((doubleDual C).obj Y) (obj h ex m)).inv ▷ (Yᘁ) ≫
        (α_ X ((doubleDual C).obj Y) (Yᘁ)).hom ≫
        X ◁ ε_ (Yᘁ) ((Yᘁ)ᘁ) ≫ (ρ_ X).hom := by
  let n := (doubleDual C).obj Y ⊙ₗ obj h ex m
  apply (cancel_epi (lineator (h (Y ⊙ₗ m)) X n).hom).mp
  have e := liftPair_action h ex (twist h ex Y m).hom (𝟙 X)
  rw [id_actionHomLeft,comp_id,comp_id,← id_comp (twist h ex Y m).hom,pairing_twist] at e
  rw [← id_comp (twist h ex Y m).hom,e,← assoc (lineator ..).hom (source ..).hom,
    source_target,assoc,assoc,← comp_whiskerRight_assoc,liftPair_action_assoc]
  monoidal


theorem unit_reduce {V : C} (g : V ⟶ V ⊗ (𝟙_ C)ᘁ) (r : V ⟶ 𝟙_ C)
    (e : g ≫ V ◁ unitRightDual.hom = (ρ_ V).inv) :
    g ≫ (r ≫ doubleDualUnit.hom) ▷ ((𝟙_ C)ᘁ) ≫ ε_ ((𝟙_ C)ᘁ) (((𝟙_ C)ᘁ)ᘁ) = r := by
  erw [comp_whiskerRight,assoc,unit_cap,← whisker_exchange_assoc,← assoc,e]
  monoidal

theorem tensor_reduce {X Y V : C} (r : V ⟶ (doubleDual C).obj X ⊗ (doubleDual C).obj Y) :
    (r ≫ (doubleDualTensor X Y).hom) ▷ ((X ⊗ Y)ᘁ) ≫ ε_ ((X ⊗ Y)ᘁ) (((X ⊗ Y)ᘁ)ᘁ) =
      V ◁ (rightDualTensorIso X Y).hom ≫ (α_ V (Yᘁ) (Xᘁ)).inv ≫
      (r ▷ (Yᘁ) ≫ (α_ _ _ _).hom ≫ (doubleDual C).obj X ◁ ε_ (Yᘁ) ((Yᘁ)ᘁ) ≫
        (ρ_ _).hom) ▷ (Xᘁ) ≫ ε_ (Xᘁ) ((Xᘁ)ᘁ) := by
  erw [comp_whiskerRight,assoc,tensor_cap,← whisker_exchange_assoc,ExactPairing.tensor_evaluation]
  dsimp [doubleDual] at *
  monoidal

/-- The unit triangle for the double-dual twist. -/
theorem twist_unit (m : M) :
    doubleDualUnit.hom ⊵ₗ obj h ex m ≫ (twist h ex (𝟙_ C) m).hom ≫ map h ex (λₗ[C] m).hom =
      (λₗ[C] (obj h ex m)).hom := by
  apply (pairing h ex m _).injective
  rw [← assoc,pairing_pre,pairing_twist,liftPair_tensor,
    ← assoc _ (source ..).hom,unit_reduce _ _ (by rw [assoc,source_unit]),liftPair_unit]

/-- The module associativity diagram for (5.3), with the canonical
monoidal structure on the double dual. -/
theorem twist_assoc (X Y : C) (m : M) :
    (doubleDualTensor X Y).hom ⊵ₗ obj h ex m ≫ (twist h ex (X ⊗ Y) m).hom ≫
      map h ex (αₗ X Y m).hom =
    (αₗ ((doubleDual C).obj X) ((doubleDual C).obj Y) (obj h ex m)).hom ≫
      (doubleDual C).obj X ⊴ₗ (twist h ex Y m).hom ≫
      (twist h ex X (Y ⊙ₗ m)).hom := by
  let a := αₗ ((doubleDual C).obj X) ((doubleDual C).obj Y) (obj h ex m)
  apply (cancel_epi a.inv).mp
  rw [Iso.inv_hom_id_assoc,← assoc a.inv,← assoc]
  apply (pairing h ex _ _).injective
  rw [pairing_pre,pairing_twist,pairing_twist,liftPair_twist,liftPair_precomp,liftPair_tensor,
    ← assoc _ _ (doubleDualTensor X Y).hom,← liftPair_precomp,comp_id,tensor_reduce,
    ← assoc _ (H _ _ ◁ _),← assoc _ ((source ..).hom ≫ _),source_tensor]
  simp only [a,assoc,Iso.hom_inv_id_assoc,comp_whiskerRight]

end CatLib.ActionEnd.Serre
