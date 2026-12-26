/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.FusionCategory.Center.FirstIndicator

/-! # The Drinfeld trace of induction of the unit without a pivot

On the conjugate summand indexed by a simple A, the reduced closure is the
product of the two traces of any comparison A ≅ A**. Its value is the paired
dimension of A, independent of that comparison.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open CatLib
open scoped MonoidalCategory
namespace CatLib.FusionCenter
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] RightRigidCategory.rightDual

section Pairing
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]

private def unitDual : (𝟙_ C)ᘁ ≅ 𝟙_ C :=
  rightDualIso (X := 𝟙_ C) HasRightDual.exact exactPairingUnit

private def unitArgumentIso {A : C} (s : A ≅ ((Aᘁ : C)ᘁ : C)) :
    (((Aᘁ : C)ᘁ : C) ⊗ ((𝟙_ C)ᘁ : C)) ≅ A :=
  whiskerLeftIso _ unitDual ≪≫ (ρ_ _) ≪≫ s.symm

private theorem unitInside {A : C} (s : A ≅ ((Aᘁ : C)ᘁ : C)) :
    let B := (Aᘁ : C)
    let D := (Bᘁ : C)
    let W := ((𝟙_ C)ᘁ : C)
    η_ (𝟙_ C) W ⊗≫ ((𝟙_ C) ◁ η_ B D) ▷ W ⊗≫ ((𝟙_ C) ⊗ B) ◁ (unitArgumentIso s).hom ⊗≫
      (𝟙_ C) ◁ ε_ A B ⊗≫ 𝟙 (𝟙_ C) = (leftQuantumTrace (rightAdjointMate s.inv)).asHom := by
  intro B D W
  let u := unitDual (C := C)
  have cup : η_ (𝟙_ C) W ≫ (𝟙_ C) ◁ u.hom = (ρ_ (𝟙_ C)).inv :=
    rightDualIso_coevaluation HasRightDual.exact exactPairingUnit
  calc
    _ = η_ (𝟙_ C) W ⊗≫ (𝟙_ C) ◁ (η_ B D ▷ W ≫ (B ⊗ D) ◁ u.hom) ⊗≫ B ◁ s.inv ⊗≫ ε_ A B := by
      dsimp only [unitArgumentIso, Iso.trans_hom, whiskerLeftIso, Iso.symm_hom, u, B, D, W]
      monoidal
    _ = (η_ (𝟙_ C) W ≫ (𝟙_ C) ◁ u.hom) ⊗≫ η_ B D ⊗≫ B ◁ s.inv ⊗≫ ε_ A B := by
      rw [← whisker_exchange]
      monoidal
    _ = _ := by
      rw [cup]
      change _ = η_ B D ≫ (s.invᘁ) ▷ D ≫ ε_ D (Dᘁ)
      rw [rightAdjointMate_comp_evaluation]
      monoidal

private theorem unitOutside {A : C} (s : A ≅ ((Aᘁ : C)ᘁ : C)) (z : 𝟙_ C ⟶ 𝟙_ C) :
    let B := (Aᘁ : C)
    let D := (Bᘁ : C)
    let W := ((𝟙_ C)ᘁ : C)
    η_ A B ⊗≫ (A ◁ z) ▷ B ⊗≫ (unitArgumentIso s).inv ▷ (𝟙_ C) ▷ B ⊗≫
      (D ◁ ε_ (𝟙_ C) W) ▷ B ⊗≫ ε_ B D =
    η_ A B ⊗≫ (A ◁ z) ▷ B ⊗≫ s.hom ▷ B ⊗≫ ε_ B D := by
  intro B D W
  let u := unitDual (C := C)
  have cap : u.hom ▷ (𝟙_ C) ≫ (ρ_ (𝟙_ C)).hom = ε_ (𝟙_ C) W :=
    rightDualIso_evaluation HasRightDual.exact exactPairingUnit
  rw [← cap]
  calc
    _ = η_ A B ⊗≫ (A ◁ z) ▷ B ⊗≫ s.hom ▷ B ⊗≫ (D ◁ (u.inv ≫ u.hom)) ▷ B ⊗≫ ε_ B D := by
      dsimp only [unitArgumentIso, Iso.trans_inv, whiskerLeftIso, Iso.symm_inv, u, B, D, W]
      monoidal
    _ = _ := by rw [u.inv_hom_id]; monoidal
end Pairing

variable (k : Type*) [Field k] [IsAlgClosed k]
  {C : Type*} [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory k C] [Fintype (SimpleClass C)]
attribute [local instance] Abelian.hasFiniteBiproducts

/-- The diagonal of the Drinfeld trace on induction of the unit is the
paired dimension of its simple label. -/
theorem induction_unit_paired_block (i : SimpleClass C) (s : i.rep ≅ ((i.repᘁ : C)ᘁ : C)) :
    let V := 𝟙_ C
    let W := fun j : SimpleClass C => (j.rep ⊗ V) ⊗ j.repᘁ
    let Z := centralInductionObj k V
    leftQuantumTrace (biproduct.ι W i ≫ centerDrinfeld Z ≫ (doubleDual C).map (biproduct.π W i)) =
      quantumDimension k (rightAdjointMate s.inv) • leftQuantumTrace s.hom := by
  intro V W Z
  let A := i.rep
  let B := (Aᘁ : C)
  let D := (Bᘁ : C)
  let E := (Vᘁ : C)
  let S := D ⊗ E
  let U := W i
  let F := inductionEndEquiv k U V (biproduct.ι W i)
  let e := unitArgumentIso s
  have ev : F.app S = U ◁ e.hom ≫ F.app A ≫ e.inv ▷ V := by
    have hn : U ◁ e.hom ≫ F.app A = F.app S ≫ e.hom ▷ V := F.naturality e.hom
    rw [← Category.assoc, hn]
    change _ = (_ ≫ e.hom ▷ V) ≫ e.inv ▷ V
    simp [Category.assoc, ← comp_whiskerRight]
  have hc := (centerDrinfeld_block Z (biproduct.ι W i) (biproduct.π W i)).trans
    (induction_diagonal_eq_reducedClosure k V i)
  apply End.ext
  refine hc.trans ?_
  change reducedClosure A V (F.app S) = _
  rw [ev, show F.app A = _ from endFamily_component_self k V i]
  let z : 𝟙_ C ⟶ V := η_ V E ⊗≫ (V ◁ η_ B D) ▷ E ⊗≫ (V ⊗ B) ◁ e.hom ⊗≫ V ◁ ε_ A B ⊗≫ 𝟙 V
  have scale : z = quantumDimension k (rightAdjointMate s.inv) • 𝟙 (𝟙_ C) := by
    have h := (TensorCategory.unitEndEquiv (k := k) (C := C)).apply_symm_apply (leftQuantumTrace (rightAdjointMate s.inv))
    change algebraMap k (End (𝟙_ C)) (quantumDimension k (rightAdjointMate s.inv)) = _ at h
    exact (unitInside s).trans (by simpa [Algebra.algebraMap_eq_smul_one] using (congrArg End.asHom h).symm)
  calc
    _ = η_ A B ⊗≫ (A ◁ z) ▷ B ⊗≫ e.inv ▷ V ▷ B ⊗≫ (D ◁ ε_ V E) ▷ B ⊗≫ ε_ B D := by
      dsimp only [reducedClosure, z, S, U, W, A, B, D, E]
      monoidal
    _ = _ := by
      rw [unitOutside s z, scale]
      simp only [MonoidalLinear.whiskerLeft_smul, MonoidalLinear.smul_whiskerRight,
        monoidalComp, Linear.comp_smul, Linear.smul_comp, whiskerLeft_id, id_whiskerRight, Category.id_comp]
      change _ • _ = _ • (η_ A B ≫ s.hom ▷ B ≫ ε_ B D)
      congr 1
      monoidal

/-- The Drinfeld trace of the induced unit computes the paired global
dimension, before choosing a pivotal structure on the fusion category. -/
theorem induction_unit_drinfeld_dimension
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    quantumDimension k (centerDrinfeld (centralInductionObj k (𝟙_ C))) = categoricalDimOfIso k s := by
  let u := (TensorCategory.unitEndEquiv (k := k) (C := C)).symm
  have sum : categoricalDimOfIso k s = ∑ i, squaredNormOfIso k (s i) := by
    unfold categoricalDimOfIso
    congr 1
    ext i
    simp
  unfold quantumDimension
  rw [induction_drinfeld_trace_sum, map_sum, sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [induction_unit_paired_block k i (s i), map_smul, squaredNormOfIso_eq]
  exact mul_comm _ _

end CatLib.FusionCenter
