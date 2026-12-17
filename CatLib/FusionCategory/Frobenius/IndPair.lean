/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 01:05:11 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IndProjective
public import CatLib.FusionCategory.Frobenius.HochschildComparison
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.Flat.Basic

/-! # Separated invariant tensors embed in invariant chains

Use the unit component of an ind-object to extend each coordinate
functional to a morphism to the tensor unit. Contracting the final
slot then recovers each coefficient of an algebraic tensor.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hochschild
open CategoryTheory MonoidalCategory Limits
open scoped IndTensor TensorProduct Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

section
variable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C]
local notation "J" => Ind.yoneda (C := C)

theorem represent_coordinate (Y : Ind C) (l : (𝟙_ (Ind C) ⟶ Y) →ₗ[ℂ] ℂ) :
    ∃ v : Y ⟶ 𝟙_ (Ind C), ∀ y : 𝟙_ (Ind C) ⟶ Y, y ≫ v = l y • 𝟙 _ := by
  let i := fusionUnitClass (C := C) ℂ
  let e : (J).obj i.rep ≅ 𝟙_ (Ind C) := (J).mapIso (fusionUnitClassRepIso ℂ)
  let w : ((J).obj i.rep ⟶ Y) →ₗ[ℂ] ((J).obj i.rep ⟶ 𝟙_ (Ind C)) :=
    (l.comp (Linear.leftComp ℂ Y e.inv)).smulRight e.hom
  let a : ∀ j : SimpleClass C, ((J).obj j.rep ⟶ Y) →ₗ[ℂ] ((J).obj j.rep ⟶ 𝟙_ (Ind C)) :=
    Function.update (fun _ => 0) i w
  obtain ⟨v,hv⟩ := ind_exists_of_simple_points ℂ a
  refine ⟨v,fun y => ?_⟩
  apply (cancel_epi e.hom).mp
  have h := hv i (e.hom ≫ y)
  rw [show a i = w from Function.update_self ..] at h
  change (e.hom ≫ y) ≫ v = l (e.inv ≫ e.hom ≫ y) • e.hom at h
  rw [← Category.assoc, h, Iso.inv_hom_id_assoc, Linear.comp_smul, Category.comp_id]

end

section
variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C]
    [MonoidalPreadditive C] {k : Type*} [Field k] [Linear k C] [MonoidalLinear k C]
    {X Y : C}

theorem pair_contract (v : Y ⟶ 𝟙_ C) (a : 𝟙_ C ⟶ X) (b : 𝟙_ C ⟶ Y)
    (t : k) (h : b ≫ v = t • 𝟙 _) :
    pair a b ≫ X ◁ v ≫ (ρ_ X).hom = t • a := by
  rw [pair_right_assoc, h, pair, tensorHom_def, MonoidalLinear.whiskerLeft_smul,
    whiskerLeft_id, Linear.comp_smul, Category.comp_id, Linear.comp_smul, Linear.smul_comp,
    unitors_inv_equal, ← rightUnitor_inv_naturality, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

theorem pairLinear_injective_of_coordinates
    (h : ∀ l : (𝟙_ C ⟶ Y) →ₗ[k] k, ∃ v : Y ⟶ 𝟙_ C, ∀ b : 𝟙_ C ⟶ Y, b ≫ v = l b • 𝟙 _) :
    Function.Injective (pairLinear k X Y) := by
  let b := Module.Free.chooseBasis k (𝟙_ C ⟶ Y)
  let e := TensorProduct.equivFinsuppOfBasisRight (M := 𝟙_ C ⟶ X) b
  intro x y hxy
  apply e.injective
  apply Finsupp.ext
  intro i
  obtain ⟨v,hv⟩ := h (b.coord i)
  have eq (z : (𝟙_ C ⟶ X) ⊗[k] (𝟙_ C ⟶ Y)) :
      e z i = pairLinear k X Y z ≫ X ◁ v ≫ (ρ_ X).hom := by
    refine TensorProduct.inductionOn z ?_ ?_
    · intro a c
      rw [pairLinear_tmul, pair_contract v a c _ (hv c)]
      exact TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply b a c i
    · intro u w hu hw
      rw [map_add, Finsupp.add_apply, hu, hw, map_add, Preadditive.add_comp]
  rw [eq, eq, hxy]

end

variable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C]

theorem pairLinear_injective (X Y : Ind C) : Function.Injective (pairLinear ℂ X Y) :=
  pairLinear_injective_of_coordinates (represent_coordinate Y)

theorem compareTwo_injective (B : Ind C) : Function.Injective (compareTwo B ℂ) :=
  (pairLinear_injective (B ⊗ B) B).comp (TensorProduct.map_injective_of_flat_flat
    (pairLinear ℂ B B) (LinearMap.id : (𝟙_ (Ind C) ⟶ B) →ₗ[ℂ] _)
    (pairLinear_injective B B) Function.injective_id)

end CatLib.Frobenius.Hochschild
