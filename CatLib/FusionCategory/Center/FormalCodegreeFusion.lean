/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.FusionCategory.Center.FormalCodegreeTransfer
public import CatLib.FusionCategory.Center.Trace
public import CatLib.TensorCategory.Pivotal.FiniteLengthTrace
public import CatLib.FusionCategory.Center.AdjunctionMultiplicities
public import CatLib.FusionCategory.Center.Abelian
public import CatLib.TensorCategory.Pivotal.PivotalGlobalDimension

/-! # Fusion coefficients of the transfer operators -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open CatLib
open scoped MonoidalCategory
namespace CatLib.FusionCenter
set_option backward.isDefEq.respectTransparency false

section Rigid
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]

theorem pivotalCap_slide (p : PivotalStructure C) {X Y : C} (k : X ⟶ Y) :
    k ▷ (Yᘁ : C) ≫ pivotalCap p Y = X ◁ kᘁ ≫ pivotalCap p X := by
  have h : k ≫ p.iso.hom.app Y = p.iso.hom.app X ≫ (kᘁ)ᘁ := p.iso.hom.naturality k
  unfold pivotalCap
  rw [← Category.assoc, ← comp_whiskerRight, h, comp_whiskerRight, Category.assoc,
    rightAdjointMate_comp_evaluation]
  exact (whisker_exchange_assoc (p.iso.hom.app X) (rightAdjointMate k) _).symm

/-- A morphism can be slid around the closed input of a pivotal partial trace. -/
theorem closeStrand_cyclic (p : PivotalStructure C) {X Y Z : C} (k : X ⟶ Y) (g : Z ⊗ Y ⟶ X) :
    closeStrand (η_ Y (Yᘁ)) (pivotalCap p Y) (g ≫ k) =
      closeStrand (η_ X (Xᘁ)) (pivotalCap p X) (Z ◁ k ≫ g) := by
  unfold closeStrand
  calc
    _ = 𝟙 Z ⊗≫ Z ◁ η_ Y (Yᘁ) ⊗≫ g ▷ (Yᘁ : C) ⊗≫ (k ▷ (Yᘁ : C) ≫ pivotalCap p Y) := by monoidal
    _ = 𝟙 Z ⊗≫ Z ◁ η_ Y (Yᘁ) ⊗≫ (g ▷ (Yᘁ : C) ≫ X ◁ kᘁ) ⊗≫ pivotalCap p X := by
      rw [pivotalCap_slide]; monoidal
    _ = 𝟙 Z ⊗≫ Z ◁ (η_ Y (Yᘁ) ≫ Y ◁ kᘁ) ⊗≫ g ▷ (Xᘁ : C) ⊗≫ pivotalCap p X := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [coevaluation_comp_rightAdjointMate]; monoidal

def transferFamily (Z : Center C) (f : Z.1 ⟶ 𝟙_ C) : tensorLeft Z.1 ⟶ 𝟭 C where
  app X := (Z.2.β X).hom ≫ X ◁ f ≫ (ρ_ X).hom
  naturality {X Y} k := by
    change Z.1 ◁ k ≫ (Z.2.β Y).hom ≫ _ = ((Z.2.β X).hom ≫ X ◁ f ≫ (ρ_ X).hom) ≫ k
    rw [Z.2.naturality_assoc, ← whisker_exchange_assoc, rightUnitor_naturality]
    simp only [Category.assoc]

/-- Isomorphic labels act by the same transfer. -/
theorem transfer_iso (p : PivotalStructure C) {X Y : C} (e : X ≅ Y) (Z : Center C) (f : Z.1 ⟶ 𝟙_ C) :
    transfer p X Z f = transfer p Y Z f := by
  let F := transferFamily Z f
  have hn : Z.1 ◁ e.inv ≫ F.app X = F.app Y ≫ e.inv := F.naturality e.inv
  have l : (F.app X ≫ e.hom) ≫ e.inv = F.app X := by
    rw [Category.assoc, Iso.hom_inv_id]
    exact Category.comp_id _
  have r : Z.1 ◁ e.inv ≫ F.app X ≫ e.hom = F.app Y := by
    rw [← Category.assoc, hn, Category.assoc, Iso.inv_hom_id]
    exact Category.comp_id _
  have h := closeStrand_cyclic p e.inv (F.app X ≫ e.hom)
  rw [l, r] at h
  exact h

attribute [local instance 2000] RightRigidCategory.rightDual

theorem transfer_unit_general (p : PivotalStructure C) (Z : Center C) (f : Z.1 ⟶ 𝟙_ C) :
    transfer p (𝟙_ C) Z f = f := by
  let V := 𝟙_ C
  let B := (Vᘁ : C)
  have hdim : p.dim V = 1 := p.dim_unit
  have hv : η_ V B ≫ pivotalCap p V = 𝟙 V := congrArg End.asHom hdim
  unfold transfer closeStrand
  rw [show (Z.2.β (𝟙_ C)).hom = _ from halfBraiding_unit Z]
  calc
    _ = 𝟙 Z.1 ⊗≫ (Z.1 ◁ η_ V B ≫ f ▷ (V ⊗ B)) ⊗≫ pivotalCap p V := by dsimp only [V, B]; monoidal
    _ = f ≫ (η_ V B ≫ pivotalCap p V) := by rw [whisker_exchange]; dsimp only [V]; monoidal
    _ = f := by rw [hv, Category.comp_id]
end Rigid

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory k C]
  [Fintype (SimpleClass C)]
attribute [local instance] Abelian.hasFiniteBiproducts

omit [Fintype (SimpleClass C)] in
/-- Transfer on a direct sum decomposes into the transfers of its summands. -/
theorem transfer_decomposition (p : PivotalStructure C) {X : C} {n : ℕ} (V : Fin n → C)
    (e : X ≅ ⨁ V) (Z : Center C) (f : Z.1 ⟶ 𝟙_ C) :
    transfer p X Z f = ∑ j, transfer p (V j) Z f := by
  let F := transferFamily Z f
  let ι (j) := biproduct.ι V j ≫ e.inv
  let π (j) := e.hom ≫ biproduct.π V j
  have total : ∑ j, π j ≫ ι j = 𝟙 X := by
    simp only [π, ι, Category.assoc, ← Preadditive.comp_sum]
    simp_rw [← Category.assoc (biproduct.π V _)]; rw [← Preadditive.sum_comp, biproduct.total]
    simp
  have sum : F.app X = ∑ j, (F.app X ≫ π j) ≫ ι j := by
    simp only [Category.assoc, ← Preadditive.comp_sum, total]
    exact (Category.comp_id _).symm
  change closeStrand _ _ (F.app X) = _
  rw [sum]
  simp only [closeStrand, monoidalComp, sum_whiskerRight, Preadditive.sum_comp, Preadditive.comp_sum]
  apply Finset.sum_congr rfl
  intro j _
  refine (closeStrand_cyclic p (ι j) (F.app X ≫ π j)).trans ?_
  have ntr : Z.1 ◁ ι j ≫ F.app X = F.app (V j) ≫ ι j := F.naturality (ι j)
  rw [← Category.assoc, ntr, Category.assoc, show ι j ≫ π j = 𝟙 _ by simp [ι, π]]
  exact congrArg (closeStrand _ _) (Category.comp_id (F.app (V j)))

/-- The transfer endomorphism of an arbitrary object is the sum of its
constituents' transfer endomorphisms with their actual multiplicities. -/
theorem transferEnd_sum_simples (p : PivotalStructure C) (X : C) :
    transferEnd k p X = ∑ i : SimpleClass C, Module.finrank k (i.rep ⟶ X) • transferEnd k p i.rep := by
  classical
  obtain ⟨n, v, ⟨e⟩⟩ := exists_rep_decomposition k X
  let Z := centralInductionObj k (𝟙_ C)
  let a := (inductionAdjunction (C := C) k).2
  let E := adjointHomLinearEquiv k a Z (𝟙_ C)
  have map (Y : C) : E (transferEnd k p Y) = transfer p Y Z (a.counit.app _) := transferEnd_counit k p Y
  apply E.injective
  rw [map_sum, map]
  simp only [map_nsmul, map]
  rw [transfer_decomposition p (fun j => (v j).rep) e Z _]
  have counts (i : SimpleClass C) : Module.finrank k (i.rep ⟶ X) = ∑ j, if v j = i then 1 else 0 := by
    refine (hom_finrank_map_of_decomposition k e (𝟭 C) i.rep).trans ?_
    apply Finset.sum_congr rfl
    intro j _
    change Module.finrank k (i.rep ⟶ (v j).rep) = _
    rw [finrank_hom_simple_simple k, ← SimpleClass.of_eq_iff, SimpleClass.of_rep, SimpleClass.of_rep]
    simp [eq_comm]
  simp_rw [counts, Finset.sum_smul]
  rw [Finset.sum_comm]
  simp

/-- The actual central loop endomorphisms multiply by the fusion coefficients
of the base category. -/
theorem transferEnd_fusion (p : PivotalStructure C) (i j : SimpleClass C) :
    transferEnd k p j.rep ≫ transferEnd k p i.rep = ∑ l : SimpleClass C,
      fusionMultiplicity k i.rep j.rep l.rep • transferEnd k p l.rep := by
  rw [← transferEnd_tensor]
  exact transferEnd_sum_simples k p _

section Unit
attribute [local instance 2000] RightRigidCategory.rightDual
variable {D : Type*} [Category* D] [Abelian D] [Linear k D] [MonoidalCategory D] [RigidCategory D]
  [MonoidalPreadditive D] [IsFusionCategory k D] [Fintype (SimpleClass D)]

include k in
omit [Fintype (SimpleClass D)] in
/-- A strand labelled by the unit acts by the identity. -/
theorem transfer_unit_over (p : PivotalStructure D) (Z : Center D) (f : Z.1 ⟶ 𝟙_ D) :
    transfer p (𝟙_ D) Z f = f := transfer_unit_general p Z f

theorem transferEnd_unit_rep_over (p : PivotalStructure D) :
    transferEnd k p (fusionUnitClass (C := D) k).rep = 𝟙 _ := by
  let a := (inductionAdjunction (C := D) k).2
  apply (a.homEquiv _ _).symm.injective
  change (transferEnd k p _).f ≫ a.counit.app _ = (𝟙 _) ≫ _
  rw [transferEnd_counit, transfer_iso p (fusionUnitClassRepIso (C := D) k), transfer_unit_over k, Category.id_comp]
end Unit

section Complex
variable {D : Type*} [Category* D] [Abelian D] [Linear ℂ D] [MonoidalCategory D] [RigidCategory D]
  [MonoidalPreadditive D] [IsFusionCategory ℂ D]

theorem transfer_unit (p : PivotalStructure D) (Z : Center D) (f : Z.1 ⟶ 𝟙_ D) :
    transfer p (𝟙_ D) Z f = f := transfer_unit_over ℂ p Z f

theorem transferEnd_unit_rep [Fintype (SimpleClass D)] (p : PivotalStructure D) :
    transferEnd ℂ p (fusionUnitClass (C := D) ℂ).rep = 𝟙 _ := transferEnd_unit_rep_over ℂ p
end Complex

end CatLib.FusionCenter
