/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 07:18:31 +08:00
-/
module

public import CatLib.TensorCategory.Module.BimoduleBaseChange

/-! # An algebra extension as a bimodule with balanced multiplication -/

@[expose] public section
noncomputable section
namespace CatLib.Bimodule
open CategoryTheory MonoidalCategory Limits MonObj Category
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] {A B : Mon C} (f : A ⟶ B)

theorem triple {X Y Z : C} (a : X ⟶ B.X) (b : Y ⟶ B.X) (c : Z ⟶ B.X) :
    (((a ⊗ₘ b) ≫ μ[B.X]) ⊗ₘ c) ≫ μ[B.X] =
      (α_ X Y Z).hom ≫ (a ⊗ₘ ((b ⊗ₘ c) ≫ μ[B.X])) ≫ μ[B.X] := by
  rw [← tensorHom_comp_whiskerRight,← tensorHom_comp_whiskerLeft,
    assoc,MonObj.mul_assoc,associator_naturality_assoc,assoc]

/-- Restrict the two regular actions along an algebra morphism. -/
def extension : Bimod A A where
  X := B.X
  actLeft := f.hom ▷ B.X ≫ μ[B.X]
  actRight := B.X ◁ f.hom ≫ μ[B.X]
  one_actLeft := by rw [← comp_whiskerRight_assoc,IsMonHom.one_hom,MonObj.one_mul]
  actRight_one := by rw [← whiskerLeft_comp_assoc,IsMonHom.one_hom,MonObj.mul_one]
  left_assoc := by
    rw [← comp_whiskerRight_assoc,IsMonHom.mul_hom]
    have ht := triple (B := B) f.hom f.hom (𝟙 B.X)
    simp only [tensorHom_id] at ht
    rw [tensorHom_def' f.hom (_ ≫ _)] at ht
    simpa only [assoc] using ht
  right_assoc := by
    rw [← whiskerLeft_comp_assoc,IsMonHom.mul_hom,eq_comm,Iso.inv_comp_eq]
    have ht := triple (B := B) (𝟙 B.X) f.hom f.hom
    simp only [id_tensorHom] at ht
    rw [MonoidalCategory.tensorHom_def] at ht
    simpa only [assoc] using ht
  middle_assoc := by
    have ht := triple (B := B) f.hom (𝟙 B.X) f.hom
    simp only [tensorHom_id,id_tensorHom] at ht
    rw [MonoidalCategory.tensorHom_def _ f.hom, tensorHom_def'] at ht
    simpa only [assoc] using ht

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
    [∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
local notation "V" => extension f

def multiplyHom : ((V).tensorBimod (V)).X ⟶ B.X :=
  coequalizer.desc μ[B.X] (by
    change (B.X ◁ f.hom ≫ μ[B.X]) ▷ B.X ≫ μ[B.X] =
      ((α_ B.X A.X B.X).hom ≫ B.X ◁ (f.hom ▷ B.X ≫ μ[B.X])) ≫ μ[B.X]
    simpa only [id_tensorHom,tensorHom_id,assoc] using
      triple (B := B) (𝟙 B.X) f.hom (𝟙 B.X))

@[reassoc] theorem projection_multiply :
    tensorProjection (V) (V) ≫ multiplyHom f = μ[B.X] := coequalizer.π_desc ..

def multiply : (V).tensorBimod (V) ⟶ (V) where
  hom := multiplyHom f
  left_act_hom := by
    apply (cancel_epi ((tensorLeft A.X).map (tensorProjection (V) (V)))).mp
    change A.X ◁ tensorProjection (V) (V) ≫ _ ≫ _ = A.X ◁ tensorProjection (V) (V) ≫ _ ≫ _
    rw [tensorProjection_left_assoc,projection_multiply,← whiskerLeft_comp_assoc,
      projection_multiply]
    change (α_ A.X B.X B.X).inv ≫ (f.hom ▷ B.X ≫ μ[B.X]) ▷ B.X ≫ μ[B.X] =
      A.X ◁ μ[B.X] ≫ f.hom ▷ B.X ≫ μ[B.X]
    rw [Iso.inv_comp_eq]
    have ht := triple (B := B) f.hom (𝟙 B.X) (𝟙 B.X)
    simp only [tensorHom_id,id_whiskerRight,id_comp] at ht
    rw [tensorHom_def'] at ht
    simpa only [assoc] using ht
  right_act_hom := by
    apply (cancel_epi ((tensorRight A.X).map (tensorProjection (V) (V)))).mp
    change tensorProjection (V) (V) ▷ A.X ≫ _ ≫ _ = tensorProjection (V) (V) ▷ A.X ≫ _ ≫ _
    rw [tensorProjection_right_assoc,projection_multiply,← comp_whiskerRight_assoc,
      projection_multiply]
    change (α_ B.X B.X A.X).hom ≫ B.X ◁ (B.X ◁ f.hom ≫ μ[B.X]) ≫ μ[B.X] =
      μ[B.X] ▷ A.X ≫ B.X ◁ f.hom ≫ μ[B.X]
    have ht := (triple (B := B) (𝟙 B.X) (𝟙 B.X) f.hom).symm
    simp only [id_tensorHom,whiskerLeft_id,id_comp] at ht
    rw [MonoidalCategory.tensorHom_def] at ht
    simpa only [assoc] using ht


attribute [local instance] Bimod.monBicategory

@[reassoc] theorem tensorProjection_natural {P Q R S : Bimod A A} (p : P ⟶ R) (q : Q ⟶ S) :
    tensorProjection P Q ≫ (p ⊗ₘ q).hom = (p.hom ⊗ₘ q.hom) ≫ tensorProjection R S := by
  rw [MonoidalCategory.tensorHom_def,MonoidalCategory.tensorHom_def]
  change tensorProjection P Q ≫ (Bimod.whiskerRight p Q).hom ≫ (Bimod.whiskerLeft R q).hom = _
  simp only [tensorProjection, Bimod.whiskerRight_hom, Bimod.whiskerLeft_hom,coequalizer.π,
    ι_colimMap_assoc,ι_colimMap,parallelPairHom_app_one,assoc]

theorem multiply_apply {P Q : Bimod A A} (p : P ⟶ V) (q : Q ⟶ V) :
    tensorProjection P Q ≫ ((p ⊗ₘ q) ≫ multiply f).hom = (p.hom ⊗ₘ q.hom) ≫ μ[B.X] := by
  change tensorProjection P Q ≫ (p ⊗ₘ q).hom ≫ multiplyHom f = _
  rw [tensorProjection_natural_assoc,projection_multiply]

end CatLib.Bimodule
