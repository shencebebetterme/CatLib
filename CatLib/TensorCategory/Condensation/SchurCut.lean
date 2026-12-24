/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 23:00:11 +08:00
-/
module

public import CatLib.TensorCategory.Condensation.SchurAction

/-! # Inserting a cup between the two copies of the regular action

Cutting either leg of the action exposes the same comultiplication
in the middle. The two resulting expressions are used to compress a
tensor of actions without interchanging tensor factors.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumSchur
open CategoryTheory Category MonoidalCategory MonObj CStarCategory
open UnitaryMonoidalCategory MonoidalPreadditive MonoidalLinear Limits
open scoped Classical ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
variable {C : Type*} [Category* C] [MonoidalCategory C]
    [Preadditive C] [Linear ℂ C] [CStarCategory C] {A : C} [MonObj A]
local notation "d" => dagger μ[A]
local notation "m" => μ[A]
local notation "u" => cup A

def cut (A : C) [MonObj A] : A ⊗ A ⟶ (A ⊗ A) ⊗ (A ⊗ A) :=
  𝟙 (A ⊗ A) ⊗≫ (A ◁ cup A) ▷ A ⊗≫ 𝟙 _

def middle (A : C) [MonObj A] : A ⊗ (A ⊗ A) ⟶ (A ⊗ A) ⊗ (A ⊗ A) :=
  A ◁ (dagger μ[A] ▷ A) ≫ A ◁ (α_ A A A).hom ≫ (α_ A A (A ⊗ A)).inv

variable [UnitaryMonoidalCategory C] (frob : IsBimoduleComultiplication (dagger μ[A]))
include frob

theorem cut_first (x : A ⟶ A) :
    cut A ≫ coact x ▷ (A ⊗ A) =
      (d ≫ A ◁ x) ▷ A ≫ (α_ A A A).hom ≫ middle A := by
  let := daggerComonObj A
  have l : d = (ρ_ A).inv ≫ A ◁ u ≫ (α_ A A A).inv ≫ m ▷ A := split_left frob
  let f := d ≫ A ◁ x
  calc
    _ = 𝟙 (A ⊗ A) ⊗≫ (A ◁ u ≫ f ▷ (A ⊗ A)) ▷ A ⊗≫ ((A ◁ (m ▷ A)) ▷ A) ⊗≫ 𝟙 _ := by
      unfold cut coact f
      monoidal
    _ = f ▷ A ⊗≫ (A ◁ ((ρ_ A).inv ≫ A ◁ u ≫ (α_ A A A).inv ≫ m ▷ A)) ▷ A ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      monoidal
    _ = _ := by rw [← l]; unfold f middle; monoidal

theorem cut_second (y : A ⟶ A) :
    cut A ≫ (A ⊗ A) ◁ act y =
      A ◁ (d ≫ y ▷ A) ≫ middle A := by
  let := daggerComonObj A
  have r : d = (λ_ A).inv ≫ (u) ▷ A ≫ (α_ A A A).hom ≫ A ◁ m := split_right frob
  let f := d ≫ y ▷ A
  calc
    _ = 𝟙 (A ⊗ A) ⊗≫ A ◁ ((u) ▷ A ≫ (A ⊗ A) ◁ f) ⊗≫ (A ◁ (A ◁ m)) ▷ A ⊗≫ 𝟙 _ := by
      unfold cut act f
      monoidal
    _ = A ◁ f ⊗≫ A ◁ (((λ_ A).inv ≫ (u) ▷ A ≫ (α_ A A A).hom ≫ A ◁ m) ▷ A) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      monoidal
    _ = _ := by rw [← r]; unfold f middle; monoidal

variable [MonoidalPreadditive C] [MonoidalLinear ℂ C]

omit frob in
theorem middle_square {r : ℂ} (s : d ≫ m = r • 𝟙 A) :
    middle A ≫ dagger (middle A) = r • 𝟙 (A ⊗ A ⊗ A) := by
  simp only [middle,DaggerCategory.dagger_comp,dagger_whiskerLeft,dagger_whiskerRight,
    DaggerCategory.dagger_dagger,show dagger (α_ A A (A ⊗ A)).inv = _ from
      (associator_unitary _ _ _).symm,show dagger (α_ A A A).hom = _ from
      associator_unitary _ _ _,Iso.symm_inv,assoc,Iso.inv_hom_id_assoc,
    ← whiskerLeft_comp,Iso.hom_inv_id_assoc,← comp_whiskerRight,s,
    smul_whiskerRight,id_whiskerRight,whiskerLeft_smul,whiskerLeft_id]

theorem cut_compression {r : ℂ} (s : d ≫ m = r • 𝟙 A) (x y : A ⟶ A) :
    cut A ≫ (coact x ⊗ₘ coact y) ≫ dagger (cut A) = r • coact (x ≫ y) := by
  have h := congrArg dagger (cut_second frob (dagger y))
  simp only [DaggerCategory.dagger_comp,dagger_whiskerLeft,dagger_whiskerRight,
    DaggerCategory.dagger_dagger,dagger_act] at h
  rw [MonoidalCategory.tensorHom_def,assoc,h,← assoc,cut_first frob,assoc,assoc,← assoc (middle A),
    middle_square s,Linear.smul_comp,id_comp,Linear.comp_smul,Linear.comp_smul]
  congr 1
  unfold coact
  monoidal

end CatLib.QuantumSchur
