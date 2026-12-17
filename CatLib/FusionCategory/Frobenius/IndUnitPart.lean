/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 01:07:00 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IndPair
public import CatLib.FusionCategory.Frobenius.IndAlgebra

/-! # Projecting an ind-object to the copies of the tensor unit

A product of two trivial summands is again trivial. The corresponding
idempotent therefore selects a subalgebra of any algebra object.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Hochschild
open CategoryTheory MonoidalCategory MonObj Limits BraidCoinvariants.IndAlgebra
open scoped Classical IndTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {C : Type} [SmallCategory C] [FusionCategory ℂ C] [BraidedCategory C]
local notation "J" => Ind.yoneda (C := C)
local notation "u" => fusionUnitClass (C := C) ℂ

def unitPart (X : Ind C) : X ⟶ X :=
  (indSimpleHomEquiv ℂ X X).symm (fun i => if i = u then LinearMap.id else 0)

omit [BraidedCategory C] in
theorem unitPart_simple {X : Ind C} (i : SimpleClass C) (x : (J).obj i.rep ⟶ X) :
    x ≫ unitPart X = if i = u then x else 0 := by
  rw [← indSimpleHomEquiv_apply ℂ, unitPart, LinearEquiv.apply_symm_apply]
  split <;> rfl

omit [BraidedCategory C] in
theorem unitPart_idem (X : Ind C) : unitPart X ≫ unitPart X = unitPart X := by
  apply ind_simple_ext ℂ
  intro i x
  rw [← Category.assoc, unitPart_simple]
  by_cases hi : i = u <;> simp only [unitPart_simple, hi, ite_true, ite_false]

theorem unitPart_point {X : Ind C} (x : 𝟙_ (Ind C) ⟶ X) : x ≫ unitPart X = x := by
  let i := (J).mapIso (fusionUnitClassRepIso (C := C) ℂ)
  apply (cancel_epi i.hom).mp
  rw [← Category.assoc, unitPart_simple u, ite_eq_left rfl]

omit [BraidedCategory C] in
theorem unitPart_natural {X Y : Ind C} (f : X ⟶ Y) :
    unitPart X ≫ f = f ≫ unitPart Y := by
  apply ind_simple_ext ℂ
  intro i x
  rw [← Category.assoc, ← Category.assoc, unitPart_simple, unitPart_simple]
  split <;> simp

abbrev simplePoints (X : Ind C) := Σ i : SimpleClass C, (J).obj i.rep ⟶ X

omit [BraidedCategory C] in
theorem joint_simple (X : Ind C) :
    Joint (A := fun x : simplePoints X => x.1.rep) (fun x => x.2) :=
  fun _ _ h => ind_simple_ext ℂ fun i x => h ⟨i,x⟩

theorem unitPart_pair {X Y Z : Ind C} (f : X ⊗ Y ⟶ Z) :
    (unitPart X ⊗ₘ unitPart Y) ≫ f ≫ unitPart Z = (unitPart X ⊗ₘ unitPart Y) ≫ f := by
  refine Joint.pairs (joint_simple X) (joint_simple Y) _ _ ?_
  rintro ⟨i,x⟩ ⟨j,y⟩
  change IndTensor.pair x y ≫ IndTensor.push (unitPart X) (unitPart Y) ≫ f ≫ unitPart Z =
    IndTensor.pair x y ≫ IndTensor.push (unitPart X) (unitPart Y) ≫ f
  rw [IndTensor.pair_push_assoc, IndTensor.pair_push_assoc, unitPart_simple, unitPart_simple,
    ← Category.assoc]
  have eq (a : (J).obj i.rep ⟶ X) (b : (J).obj j.rep ⟶ Y) :
      IndTensor.pair a b = IndTensor.pair (𝟙 _) (𝟙 _) ≫ (a ⊗ₘ b) := by
    change _ = _ ≫ IndTensor.push a b
    rw [IndTensor.pair_push, Category.id_comp, Category.id_comp]
  rw [eq]
  split_ifs with hi hj
  · subst i; subst j
    let e := fusionUnitClassRepIso (C := C) ℂ
    let t := (J).mapIso ((λ_ (𝟙_ C)).symm ≪≫ (e.symm ⊗ᵢ e.symm))
    apply (cancel_epi t.hom).mp
    rw [← Category.assoc]
    exact unitPart_point _
  all_goals simp only [MonoidalPreadditive.zero_tensor, MonoidalPreadditive.tensor_zero,
    comp_zero, zero_comp]

theorem unitPart_mul (B : Ind C) [MonObj B] :
    (unitPart B ⊗ₘ unitPart B) ≫ μ[B] ≫ unitPart B = (unitPart B ⊗ₘ unitPart B) ≫ μ[B] :=
  unitPart_pair _

end CatLib.Frobenius.Hochschild
