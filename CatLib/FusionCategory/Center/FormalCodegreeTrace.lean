/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.FusionCategory.Center.FormalCodegreeTransfer
public import CatLib.FusionCategory.Center.FirstIndicator

/-! # The pivotal trace of a nontrivial central loop

Restrict the loop to a conjugate summand of central induction. Closing the
right strand of its diagonal leaves a morphism from the unit to the dual of
the loop label. For a nonunit simple this morphism vanishes.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open CatLib
open scoped MonoidalCategory

namespace CatLib.FusionCenter
set_option backward.isDefEq.respectTransparency false

section Ribbon
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]

/-- Close the last label of a natural family, keeping the test object A. -/
def wrapAt (p : PivotalStructure C) (A X : C) {U : C}
    (g : U ⊗ (A ⊗ X) ⟶ (A ⊗ X) ⊗ 𝟙_ C) : U ⊗ A ⟶ A ⊗ 𝟙_ C :=
  𝟙 (U ⊗ A) ⊗≫ (U ⊗ A) ◁ η_ X (Xᘁ) ⊗≫ g ▷ (Xᘁ : C) ⊗≫ A ◁ pivotalCap p X ⊗≫ 𝟙 (A ⊗ 𝟙_ C)

private theorem wrapAt_central (p : PivotalStructure C) (A X : C) (Z : Center C)
    (f : Z.1 ⟶ 𝟙_ C) :
    (Z.2.β A).hom ≫ A ◁ transfer p X Z f =
      wrapAt p A X ((Z.2.β (A ⊗ X)).hom ≫ (A ⊗ X) ◁ f) := by
  rw [Z.2.monoidal]
  dsimp only [wrapAt, transfer, closeStrand, Iso.trans_hom, Iso.symm_hom, whiskerRightIso, whiskerLeftIso]
  calc
    _ = 𝟙 (Z.1 ⊗ A) ⊗≫ ((Z.2.β A).hom ▷ (𝟙_ C) ≫ (A ⊗ Z.1) ◁ η_ X (Xᘁ)) ⊗≫
        (A ◁ ((Z.2.β X).hom ≫ X ◁ f)) ▷ (Xᘁ : C) ⊗≫ A ◁ pivotalCap p X ⊗≫ 𝟙 (A ⊗ 𝟙_ C) := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

private theorem wrapAt_precomp (p : PivotalStructure C) (A X : C) {U V : C}
    (f : U ⟶ V) (g : V ⊗ (A ⊗ X) ⟶ (A ⊗ X) ⊗ 𝟙_ C) :
    f ▷ A ≫ wrapAt p A X g = wrapAt p A X (f ▷ (A ⊗ X) ≫ g) := by
  unfold wrapAt
  calc
    _ = 𝟙 (U ⊗ A) ⊗≫ ((f ▷ A) ▷ (𝟙_ C) ≫ (V ⊗ A) ◁ η_ X (Xᘁ)) ⊗≫
        g ▷ (Xᘁ : C) ⊗≫ A ◁ pivotalCap p X ⊗≫ 𝟙 (A ⊗ 𝟙_ C) := by monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

/-- Closing the conjugate summand after transposing the universal family. -/
private def loopDiagonal (p : PivotalStructure C) (A X : C)
    (g : ((A ⊗ 𝟙_ C) ⊗ (Aᘁ : C)) ⊗ (A ⊗ X) ⟶ (A ⊗ X) ⊗ 𝟙_ C) :
    (A ⊗ 𝟙_ C) ⊗ (Aᘁ : C) ⟶ (A ⊗ 𝟙_ C) ⊗ (Aᘁ : C) :=
  tensorRightHomEquiv _ A (Aᘁ : C) _ (wrapAt p A X g)

private def loopPartial (p : PivotalStructure C) (A X : C)
    (g : ((A ⊗ 𝟙_ C) ⊗ (Aᘁ : C)) ⊗ (A ⊗ X) ⟶ (A ⊗ X) ⊗ 𝟙_ C) :
    A ⊗ 𝟙_ C ⟶ A ⊗ 𝟙_ C :=
  let L := A ⊗ 𝟙_ C
  let B := (Aᘁ : C)
  𝟙 L ⊗≫ L ◁ η_ B (Bᘁ) ⊗≫ loopDiagonal p A X g ▷ (Bᘁ : C) ⊗≫ L ◁ pivotalCap p B ⊗≫ 𝟙 L

variable [Preadditive C] [MonoidalPreadditive C]

private theorem loopPartial_match (p : PivotalStructure C) (A X : C) (hz : ∀ f : 𝟙_ C ⟶ (Xᘁ : C), f = 0)
    (b : A ⊗ X ⟶ A) (a : A ⟶ A ⊗ X) :
    let L := A ⊗ 𝟙_ C
    let B := (Aᘁ : C)
    let U := L ⊗ B
    loopPartial p A X (U ◁ b ≫ (α_ L B A).hom ≫ L ◁ ε_ A B ≫ (ρ_ L).hom ≫ a ▷ (𝟙_ C)) = 0 := by
  intro L B U
  let E := (Xᘁ : C)
  let D := (Bᘁ : C)
  let v : 𝟙_ C ⟶ E ⊗ (B ⊗ D) := η_ B D ⊗≫ (B ◁ η_ A B) ▷ D ⊗≫
    ((B ⊗ A) ◁ η_ X E) ▷ B ▷ D ⊗≫ (B ◁ b) ▷ E ▷ B ▷ D ⊗≫ ε_ A B ▷ E ▷ B ▷ D ⊗≫ 𝟙 (E ⊗ (B ⊗ D))
  let g : L ⊗ E ⟶ L := 𝟙 (L ⊗ E) ⊗≫ (a ▷ (𝟙_ C)) ▷ E ⊗≫ A ◁ pivotalCap p X ⊗≫ 𝟙 L
  let z : 𝟙_ C ⟶ E := v ⊗≫ E ◁ pivotalCap p B ⊗≫ 𝟙 E
  calc
    _ = 𝟙 L ⊗≫ L ◁ v ⊗≫ (g ▷ (B ⊗ D) ≫ L ◁ pivotalCap p B) ⊗≫ 𝟙 L := by
      dsimp only [loopPartial, loopDiagonal, wrapAt, tensorRightHomEquiv, Equiv.coe_fn_mk, v, g, U, L, B, D, E]
      monoidal
    _ = 𝟙 L ⊗≫ L ◁ z ⊗≫ g := by
      rw [← whisker_exchange]; dsimp only [z]; monoidal
    _ = 0 := by rw [hz z]; simp [monoidalComp]

end Ribbon

variable (k : Type*) [Field k] [IsAlgClosed k]
  {C : Type*} [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory k C] [Fintype (SimpleClass C)]
attribute [local instance] Abelian.hasFiniteBiproducts

private theorem end_counit_eq (V : C) : (inductionAdjunction (C := C) k).2.counit.app V = endCounit k V := by
  change 𝟙 _ ≫ endCounit k V = _
  simp

/-- A central loop acts on each component of the induction end by closing
the loop label in its universal natural family. -/
theorem transfer_family (p : PivotalStructure C) (A X : C) {U : C}
    (i : U ⟶ inductionEnd (𝟙_ C)) :
    (inductionEndEquiv k U (𝟙_ C) (i ≫ (transferEnd k p X).f)).app A =
      wrapAt p A X ((inductionEndEquiv k U (𝟙_ C) i).app (A ⊗ X)) := by
  let V := 𝟙_ C
  let Z := centralInductionObj k V
  let h := transferEnd k p X
  have ev (T : C) : (Z.2.β T).hom ≫ T ◁ endCounit k V = (endEvaluation k V).app T :=
    crossing_endCounit k Z.2 (endCrossing_evaluation k V) T
  have te : h.f ≫ endCounit k V = transfer p X Z (endCounit k V) := by
    have H := transferEnd_counit k p X
    dsimp only at H
    rw [end_counit_eq] at H
    exact H
  rw [inductionEndEquiv_app, inductionEndEquiv_app, comp_whiskerRight, Category.assoc,
    ← ev, ← ev, ← Category.assoc (h.f ▷ A), h.comm, Category.assoc, ← whiskerLeft_comp, te,
    wrapAt_central, wrapAt_precomp]

private theorem transfer_block (p : PivotalStructure C) (X : C) (i : SimpleClass C) :
    let W := fun j : SimpleClass C => (j.rep ⊗ 𝟙_ C) ⊗ (j.repᘁ : C)
    let F := inductionEndEquiv k (W i) (𝟙_ C) (biproduct.ι W i)
    biproduct.ι W i ≫ (transferEnd k p X).f ≫ biproduct.π W i =
      loopDiagonal p i.rep X (F.app (i.rep ⊗ X)) := by
  intro W F
  apply (tensorRightHomEquiv _ i.rep (i.repᘁ : C) _).symm.injective
  rw [← Category.assoc]
  exact (inductionEndEquiv_app_rep k _ i).symm.trans <|
    (transfer_family k p i.rep X (biproduct.ι W i)).trans (Equiv.symm_apply_apply ..).symm

private theorem loopPartial_zero (p : PivotalStructure C) (X : C) (hz : ∀ f : 𝟙_ C ⟶ (Xᘁ : C), f = 0)
    (i : SimpleClass C) :
    let W := fun j : SimpleClass C => (j.rep ⊗ 𝟙_ C) ⊗ (j.repᘁ : C)
    let F := inductionEndEquiv k (W i) (𝟙_ C) (biproduct.ι W i)
    loopPartial p i.rep X (F.app (i.rep ⊗ X)) = 0 := by
  intro W F
  obtain ⟨n, v, ⟨e⟩⟩ := exists_rep_decomposition k (i.rep ⊗ X)
  dsimp only [F]
  rw [endFamily_sum k (biproduct.ι W i) e]
  have expand (g : Fin n → (W i ⊗ (i.rep ⊗ X) ⟶ (i.rep ⊗ X) ⊗ 𝟙_ C)) :
      loopPartial p i.rep X (∑ l, g l) = ∑ l, loopPartial p i.rep X (g l) := by
    simp only [loopPartial, loopDiagonal, wrapAt, tensorRightHomEquiv, Equiv.coe_fn_mk, monoidalComp,
      sum_whiskerRight, Preadditive.comp_sum, Preadditive.sum_comp]
  rw [expand]
  apply Finset.sum_eq_zero
  intro l _
  have component (j : SimpleClass C) (b : i.rep ⊗ X ⟶ j.rep) (a : j.rep ⟶ i.rep ⊗ X) :
      loopPartial p i.rep X ((W i) ◁ b ≫ F.app j.rep ≫ a ▷ (𝟙_ C)) = 0 := by
    by_cases he : i = j
    · subst j
      dsimp only [F]
      rw [endFamily_component_self]
      simpa only [Category.assoc] using loopPartial_match p i.rep X hz b a
    · dsimp only [F]
      rw [endFamily_component_ne k (𝟙_ C) he]
      simp [loopPartial, loopDiagonal, wrapAt, tensorRightHomEquiv, monoidalComp]
  exact component (v l) _ _

/-- A transfer can go from summand i to summand j only if i occurs in j ⊗ X. -/
theorem transfer_block_zero (p : PivotalStructure C) (X : C) (i j : SimpleClass C)
    (h : ∀ f : i.rep ⟶ j.rep ⊗ X, f = 0) :
    let W := fun l : SimpleClass C => (l.rep ⊗ 𝟙_ C) ⊗ (l.repᘁ : C)
    biproduct.ι W i ≫ (transferEnd k p X).f ≫ biproduct.π W j = 0 := by
  intro W
  have hz := endFamily_component_zero k (𝟙_ C) _ i h
  apply (tensorRightHomEquiv _ j.rep (j.repᘁ : C) _).symm.injective
  rw [← Category.assoc,← inductionEndEquiv_app_rep k,transfer_family,hz]
  simp [wrapAt,tensorRightHomEquiv,monoidalComp]

/-- Vanishing holds separately on each diagonal block of the transfer. -/
theorem transfer_block_trace_nonunit (p : PivotalStructure C) (x : SimpleClass C)
    (hx : x ≠ fusionUnitClass k) (i : SimpleClass C) :
    let W := fun j : SimpleClass C => (j.rep ⊗ 𝟙_ C) ⊗ (j.repᘁ : C)
    leftQuantumTrace ((biproduct.ι W i ≫ (transferEnd k p x.rep).f ≫ biproduct.π W i) ≫
      p.iso.hom.app (W i)) = 0 := by
  let W := fun i : SimpleClass C => (i.rep ⊗ 𝟙_ C) ⊗ (i.repᘁ : C)
  let g := (transferEnd k p x.rep).f
  let : Simple (x.repᘁ : C) := simple_rightDual k _
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  have hz (f : 𝟙_ C ⟶ (x.repᘁ : C)) : f = 0 := by
    by_contra hf
    let := (isIso_iff_nonzero f).mpr hf
    let := RightRigidCategory.rightDual (𝟙_ C)
    let e : x.rep ≅ 𝟙_ C := p.iso.app x.rep ≪≫ dualIso (asIso f) ≪≫
      rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit
    exact hx ((SimpleClass.eq_fusionUnitClass_iff k).mpr ⟨e⟩)
  apply End.ext
  rw [show biproduct.ι W i ≫ g ≫ biproduct.π W i = _ from transfer_block k p x.rep i,
    pivotalTrace_close_right]
  let L := i.rep ⊗ 𝟙_ C
  let g' := loopPartial p i.rep x.rep ((inductionEndEquiv k (W i) _ (biproduct.ι W i)).app (i.rep ⊗ x.rep))
  calc
    _ = η_ L (Lᘁ) ≫ g' ▷ (Lᘁ : C) ≫ pivotalCap p L := by
      dsimp only [g', loopPartial, pivotalCap, L, W]; monoidal
    _ = 0 := by rw [show g' = 0 from loopPartial_zero k p x.rep hz i]; simp

/-- The trace of the transfer endomorphism of the induced unit vanishes on
every nonunit simple of a pivotal complex fusion category, in every rank. -/
theorem transferEnd_trace_nonunit (p : PivotalStructure C) (x : SimpleClass C) (hx : x ≠ fusionUnitClass k) :
    quantumDimension k ((transferEnd k p x.rep).f ≫ p.iso.hom.app (inductionEnd (𝟙_ C))) = 0 := by
  let W := fun i : SimpleClass C => (i.rep ⊗ 𝟙_ C) ⊗ (i.repᘁ : C)
  let Z := inductionEnd (𝟙_ C)
  let g := (transferEnd k p x.rep).f
  have block (i : SimpleClass C) :
      leftQuantumTrace ((biproduct.ι W i ≫ g ≫ biproduct.π W i) ≫ p.iso.hom.app (W i)) = 0 :=
    transfer_block_trace_nonunit k p x hx i
  have total : (∑ i, biproduct.π W i ≫ biproduct.ι W i) ≫ g = g := by rw [biproduct.total, Category.id_comp]
  have tsum (f : SimpleClass C → (Z ⟶ (doubleDual C).obj Z)) :
      leftQuantumTrace (∑ i, f i) = ∑ i, leftQuantumTrace (f i) := by
    apply End.ext
    simp [leftQuantumTrace, sum_whiskerRight, Preadditive.sum_comp, Preadditive.comp_sum]
  have zero : leftQuantumTrace (g ≫ p.iso.hom.app Z) = 0 := by
    rw [← total, Preadditive.sum_comp, Preadditive.sum_comp, tsum]
    apply Finset.sum_eq_zero
    intro i _
    rw [Category.assoc, Category.assoc, leftQuantumTrace_cyclic]
    have h : biproduct.π W i ≫ p.iso.hom.app (W i) = p.iso.hom.app Z ≫ (doubleDual C).map (biproduct.π W i) :=
      p.iso.hom.naturality (biproduct.π W i)
    simpa only [Category.assoc, h] using block i
  exact (congrArg (TensorCategory.unitEndEquiv (k := k) (C := C)).symm zero).trans (map_zero _)

end CatLib.FusionCenter
