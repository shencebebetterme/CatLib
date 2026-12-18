/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 21:17:45 +08:00
-/
module

public import CatLib.FusionCategory.Braid.CommonBoson
public import CatLib.FusionCategory.Dimension.Gap
public import CatLib.FusionCategory.BosonAlgebra
public import CatLib.TensorCategory.Deequivariantization.BraidedFusion
public import CatLib.FusionCategory.Center.AdjunctionMultiplicities

/-! # Splitting the two-dimensional simples by a transparent boson -/

@[expose] public section
noncomputable section
namespace CatLib.DegreeTwo
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [BraidedFusionCategory k C]
attribute [local instance] Abelian.hasFiniteBiproducts
local notation "I" => SimpleClass C
local notation "d" => (fun i : I => fusionFPDim k (SimpleClass.rep i))
local notation "e" => fusionUnitClass (C := C) k
local notation "B" => fusionBasedRingData (C := C) k
local notation "P" => ClosedSimpleClasses.invertibles k C

open Limits BraidedCategory
attribute [local instance] preservesBinaryBiproducts_of_preservesBiproducts
set_option maxHeartbeats 800000

/-- A dominant tensor functor which splits all dimension-two simples
has pointed target when these are the only noninvertible simples. -/
theorem pointed_target {D : Type*} [Category* D] [FusionCategory k D] (s : Small k C)
    (F : C ⥤ D) [F.Additive] [F.Monoidal] (dom : IsDominant F)
    (split : ∀ i : SimpleClass C, ¬ IsTensorInvertible i.rep → ¬ Simple (F.obj i.rep)) :
    IsPointedTensorCategory (C := D) := by
  let := SimpleClass.fintype k D
  let S := ClosedSimpleClasses.invertibles k D
  have image (X : C) : S.property (F.obj X) := by
    obtain ⟨n,v,⟨u⟩⟩ := FusionCenter.exists_rep_decomposition k X
    apply S.isTensor.of_iso (F.mapIso u ≪≫ F.mapBiproduct (fun i => (v i).rep)).symm
    apply S.isTensor.sum
    intro l
    by_cases hi : IsTensorInvertible (v l).rep
    · rw [ClosedSimpleClasses.invertibles_property]
      exact fun _ _ _ inc => inc _ (hi.map F)
    rintro j ⟨f,hf⟩
    let := mono_of_nonzero_from_simple hf
    have gap := fusionFPDim_gap_of_mono k f (by
      intro iso
      exact split _ hi (Simple.of_iso (asIso f).symm))
    dsimp only [Function.comp_apply] at gap
    rw [fusionFPDim_map k F (fun X Y => (Functor.Monoidal.μIso F X Y).symm)
      (Functor.Monoidal.εIso F).symm] at gap
    have dim : fusionFPDim k (v l).rep = 2 := two s hi
    apply tensorInvertible_of_fusionFPDim_sq k j
    have le := one_le_fusionFPDim_of_nonzero k j.rep (Simple.not_isZero _)
    rw [show fusionFPDim k j.rep = 1 by linarith,one_pow]
  intro Y _
  let j := SimpleClass.of Y
  obtain ⟨X,W,f,g,hf,hg⟩ := dom j.rep
  have hj := (S.simple_rep j).mp (S.isTensor.subquotient ⟨W,f,g,hf,hg⟩ (image X))
  exact IsTensorInvertible.of_iso hj (SimpleClass.repOfIso Y)

private def homSum (k : Type*) [Field k] {D : Type*} [Category* D] [FusionCategory k D]
    (X : D) : (X ⟶ X ⊞ X) ≃ₗ[k] (X ⟶ X) × (X ⟶ X) where
  toFun f := (f ≫ biprod.fst, f ≫ biprod.snd)
  invFun p := biprod.lift p.1 p.2
  left_inv f := by ext <;> simp
  right_inv f := by simp
  map_add' f g := by simp
  map_smul' a f := by simp

theorem fixed_end {J : C} [MonObj (𝟙_ C ⊞ J)] {X : C} [Simple X]
    (u : J ⊗ X ≅ X) :
    let M := (rightModuleMonad (𝟙_ C ⊞ J)).free.obj X
    Module.finrank k (M ⟶ M) = 2 := by
  let M := (rightModuleMonad (𝟙_ C ⊞ J)).free.obj X
  let t : X ⊗ (𝟙_ C ⊞ J) ≅ X ⊞ X := (tensorLeft X).mapBiprod (𝟙_ C) J ≪≫
    biprod.mapIso (ρ_ X) (β_ X J ≪≫ u)
  let q : (M ⟶ M) ≃ₗ[k] (X ⟶ X) × (X ⟶ X) :=
    (LinearAdjunction.homEquiv k (RightModules.freeAdjunction (𝟙_ C ⊞ J)) X M).symm ≪≫ₗ
      Linear.homCongr k (Iso.refl X) t ≪≫ₗ homSum k X
  exact q.finrank_eq.trans (by rw [Module.finrank_prod,finrank_endomorphism_simple_eq_one k])

omit [IsAlgClosed k] in
theorem transparent_sum {J : C} (tr : braidedCentralizer (⊤ : ObjectProperty C) J) (X : C) :
    Centralizes X (𝟙_ C ⊞ J) := by
  let F := tensorLeft X
  let h := congrArg F.map (show (biprod.fst : 𝟙_ C ⊞ J ⟶ _) ≫ biprod.inl +
    biprod.snd ≫ biprod.inr = 𝟙 _ from biprod.total)
  rw [F.map_add,F.map_comp,F.map_comp,F.map_id] at h
  have l : X ◁ (biprod.inl : 𝟙_ C ⟶ 𝟙_ C ⊞ J) ≫ (doubleBraiding X _).hom =
      X ◁ (biprod.inl : 𝟙_ C ⟶ 𝟙_ C ⊞ J) := by
    rw [← doubleBraiding_naturality_right, (Centralizes.unit_left X).symm, Category.id_comp]
  have r : X ◁ (biprod.inr : J ⟶ 𝟙_ C ⊞ J) ≫ (doubleBraiding X _).hom =
      X ◁ (biprod.inr : J ⟶ 𝟙_ C ⊞ J) := by
    rw [← doubleBraiding_naturality_right,(tr X trivial).symm,Category.id_comp]
  change (doubleBraiding X _).hom = 𝟙 _
  dsimp [F] at h
  conv_lhs => rw [← Category.id_comp (doubleBraiding X _).hom,← h]
  rw [Preadditive.add_comp,Category.assoc,Category.assoc,l,r]
  exact h

end CatLib.DegreeTwo
