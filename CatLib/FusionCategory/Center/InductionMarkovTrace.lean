/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.FusionCategory.Center.FormalCodegreeTrace
public import CatLib.FusionCategory.Center.CounitSection
public import CatLib.FusionCategory.Indicators.IndicatorSpherical

/-! # The unit coefficient of the trace on central induction

For a central endomorphism of the induction of V, close the right strand
of each simple diagonal. A term of its adjoint supported at X factors
through a map from the unit to the dual of X. Consequently only the
unit coefficient can contribute to the trace.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open CatLib CatLib.FusionCenter
open scoped MonoidalCategory
namespace CatLib.InductionTrace
set_option backward.isDefEq.respectTransparency false

section Diagram
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]

/-- Evaluation of the X-component of an adjoint map on the A-diagonal. -/
private def block {A X V : C} (q : (X ⊗ V) ⊗ (Xᘁ : C) ⟶ V)
    (g : ((A ⊗ V) ⊗ (Aᘁ : C)) ⊗ (A ⊗ X) ⟶ (A ⊗ X) ⊗ V) :
    (A ⊗ V) ⊗ (Aᘁ : C) ⟶ (A ⊗ V) ⊗ (Aᘁ : C) :=
  let U := (A ⊗ V) ⊗ (Aᘁ : C)
  tensorRightHomEquiv U A (Aᘁ : C) (A ⊗ V)
    (𝟙 (U ⊗ A) ⊗≫ (U ⊗ A) ◁ η_ X (Xᘁ) ⊗≫ g ▷ (Xᘁ : C) ⊗≫ A ◁ q ⊗≫ 𝟙 (A ⊗ V))

private def closeBlock {A X V : C} (p : PivotalStructure C) (q : (X ⊗ V) ⊗ (Xᘁ : C) ⟶ V)
    (g : ((A ⊗ V) ⊗ (Aᘁ : C)) ⊗ (A ⊗ X) ⟶ (A ⊗ X) ⊗ V) : A ⊗ V ⟶ A ⊗ V :=
  let L := A ⊗ V
  let B := (Aᘁ : C)
  𝟙 L ⊗≫ L ◁ η_ B (Bᘁ) ⊗≫ block q g ▷ (Bᘁ : C) ⊗≫ L ◁ pivotalCap p B ⊗≫ 𝟙 L

variable [Preadditive C] [MonoidalPreadditive C]

private theorem closeBlock_match {A X V : C} (p : PivotalStructure C)
    (q : (X ⊗ V) ⊗ (Xᘁ : C) ⟶ V) (hz : ∀ f : 𝟙_ C ⟶ (Xᘁ : C), f = 0)
    (b : A ⊗ X ⟶ A) (a : A ⟶ A ⊗ X) :
    let L := A ⊗ V
    let B := (Aᘁ : C)
    let U := L ⊗ B
    closeBlock p q (U ◁ b ≫ (α_ L B A).hom ≫ L ◁ ε_ A B ≫ (ρ_ L).hom ≫ a ▷ V) = 0 := by
  intro L B U
  let D := (Bᘁ : C)
  let E := (Xᘁ : C)
  let v : 𝟙_ C ⟶ E ⊗ (B ⊗ D) := η_ B D ⊗≫ (B ◁ η_ A B) ▷ D ⊗≫
    ((B ⊗ A) ◁ η_ X E) ▷ B ▷ D ⊗≫ (B ◁ b) ▷ E ▷ B ▷ D ⊗≫ ε_ A B ▷ E ▷ B ▷ D ⊗≫ 𝟙 (E ⊗ (B ⊗ D))
  let g : L ⊗ E ⟶ L := 𝟙 (L ⊗ E) ⊗≫ (a ▷ V) ▷ E ⊗≫ A ◁ q ⊗≫ 𝟙 L
  let z : 𝟙_ C ⟶ E := v ⊗≫ E ◁ pivotalCap p B ⊗≫ 𝟙 E
  calc
    _ = 𝟙 L ⊗≫ L ◁ v ⊗≫ (g ▷ (B ⊗ D) ≫ L ◁ pivotalCap p B) ⊗≫ 𝟙 L := by
      dsimp only [closeBlock, block, tensorRightHomEquiv, Equiv.coe_fn_mk, v, g, U, L, B, D, E]
      monoidal
    _ = 𝟙 L ⊗≫ L ◁ z ⊗≫ g := by rw [← whisker_exchange]; dsimp only [z]; monoidal
    _ = 0 := by rw [hz z]; simp [monoidalComp]

end Diagram

variable (k : Type*) [Field k] [IsAlgClosed k]
  {C : Type*} [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory k C] [Fintype (SimpleClass C)]
attribute [local instance] Abelian.hasFiniteBiproducts

private theorem closeBlock_zero {V X : C} (p : PivotalStructure C)
    (q : (X ⊗ V) ⊗ (Xᘁ : C) ⟶ V) (hz : ∀ f : 𝟙_ C ⟶ (Xᘁ : C), f = 0) (i : SimpleClass C) :
    let W := fun j : SimpleClass C => (j.rep ⊗ V) ⊗ (j.repᘁ : C)
    let F := inductionEndEquiv k (W i) V (biproduct.ι W i)
    closeBlock p q (F.app (i.rep ⊗ X)) = 0 := by
  intro W F
  obtain ⟨n, v, ⟨e⟩⟩ := exists_rep_decomposition k (i.rep ⊗ X)
  dsimp only [F]
  rw [endFamily_sum k (biproduct.ι W i) e]
  have expand (g : Fin n → (W i ⊗ (i.rep ⊗ X) ⟶ (i.rep ⊗ X) ⊗ V)) :
      closeBlock p q (∑ l, g l) = ∑ l, closeBlock p q (g l) := by
    simp only [closeBlock, block, tensorRightHomEquiv, Equiv.coe_fn_mk, monoidalComp,
      sum_whiskerRight, Preadditive.comp_sum, Preadditive.sum_comp]
  rw [expand]
  apply Finset.sum_eq_zero
  intro l _
  have component (j : SimpleClass C) (b : i.rep ⊗ X ⟶ j.rep) (a : j.rep ⟶ i.rep ⊗ X) :
      closeBlock p q ((W i) ◁ b ≫ F.app j.rep ≫ a ▷ V) = 0 := by
    by_cases he : i = j
    · subst j
      dsimp only [F]
      rw [endFamily_component_self]
      simpa only [Category.assoc] using closeBlock_match p q hz b a
    · dsimp only [F]
      rw [endFamily_component_ne k V he]
      simp [closeBlock, block, tensorRightHomEquiv, monoidalComp]
  exact component (v l) _ _


/-- The diagonal of a central endomorphism is the sum of its adjoint's
components, evaluated at the corresponding tensor products of simples. -/
private theorem diagonal_eq_sum {V : C} (t : centralInductionObj k V ⟶ centralInductionObj k V)
    (i : SimpleClass C) :
    let W := fun j : SimpleClass C => (j.rep ⊗ V) ⊗ (j.repᘁ : C)
    let F := inductionEndEquiv k (W i) V (biproduct.ι W i)
    let q := fun j => biproduct.ι W j ≫ t.f ≫ endCounit k V
    biproduct.ι W i ≫ t.f ≫ biproduct.π W i =
      ∑ x : SimpleClass C, block (q x) (F.app (i.rep ⊗ x.rep)) := by
  intro W F q
  let Z := centralInductionObj k V
  let A := i.rep
  let U := W i
  let m := t.f ≫ endCounit k V
  let B := (endCrossingIso k A V).hom
  let inc := biproduct.ι W i
  let bend := tensorRightHomEquiv U A (Aᘁ : C) (A ⊗ V)
  have ev : B ≫ A ◁ endCounit k V = (endEvaluation k V).app A :=
    crossing_endCounit k Z.2 (endCrossing_evaluation k V) A
  have col : bend.symm (inc ≫ t.f ≫ biproduct.π W i) = inc ▷ A ≫ B ≫ A ◁ m := by
    have e := inductionEndEquiv_app_rep k (V := V) (inc ≫ t.f) i
    calc
      _ = (inductionEndEquiv k U V (inc ≫ t.f)).app A := by simpa only [Category.assoc] using e.symm
      _ = _ := by
        rw [inductionEndEquiv_app, comp_whiskerRight, Category.assoc, ← ev, ← Category.assoc (t.f ▷ A)]
        change _ ≫ ((t.f ▷ A ≫ (Z.2.β A).hom) ≫ _) = _
        rw [t.comm, Category.assoc, ← whiskerLeft_comp]
        rfl
  have total : m = ∑ x, biproduct.π W x ≫ q x := by
    change m = ∑ x, biproduct.π W x ≫ biproduct.ι W x ≫ m
    simp_rw [← Category.assoc]
    rw [← Preadditive.sum_comp, biproduct.total, Category.id_comp]
  have term (x : SimpleClass C) : inc ▷ A ≫ B ≫ A ◁ (biproduct.π W x ≫ q x) =
      bend.symm (block (q x) (F.app (A ⊗ x.rep))) := by
    rw [whiskerLeft_comp, ← Category.assoc B, ← Category.assoc (inc ▷ A)]
    rw [show inc ▷ A ≫ B ≫ A ◁ biproduct.π W x = _ from endCrossing_projection k V A inc x]
    dsimp only [block, bend]
    rw [Equiv.symm_apply_apply]
    dsimp only [tensorRightHomEquiv, Equiv.coe_fn_mk, F]
    monoidal
  apply bend.symm.injective
  rw [col, total, whiskerLeft_sum, Preadditive.comp_sum, Preadditive.comp_sum]
  simp_rw [term]
  simp only [bend, A, tensorRightHomEquiv, Equiv.coe_fn_symm_mk, sum_whiskerRight, Preadditive.sum_comp]

/-- A central endomorphism of an induced object whose adjoint has zero unit
coefficient has zero pivotal trace. -/
theorem trace_eq_zero_of_unit_coefficient_zero (p : PivotalStructure C) {V : C}
    (t : centralInductionObj k V ⟶ centralInductionObj k V)
    (h : FusionCenter.endCounitSection k V ≫ t.f ≫ endCounit k V = 0) :
    quantumDimension k (t.f ≫ p.iso.hom.app (inductionEnd V)) = 0 := by
  let W := fun j : SimpleClass C => (j.rep ⊗ V) ⊗ (j.repᘁ : C)
  let F (i : SimpleClass C) := inductionEndEquiv k (W i) V (biproduct.ι W i)
  let q := fun j => biproduct.ι W j ≫ t.f ≫ endCounit k V
  let u := fusionUnitClass (C := C) k
  have qu : q u = 0 := by
    have hu := FusionCenter.endCounit_section_projection k V
    have pre := biproduct.ι W u ≫= hu
    change biproduct.ι W u ≫ endCounit k V ≫ FusionCenter.endCounitSection k V =
      biproduct.ι W u ≫ biproduct.π W u ≫ biproduct.ι W u at pre
    rw [biproduct.ι_π_self_assoc] at pre
    change biproduct.ι W u ≫ t.f ≫ endCounit k V = 0
    rw [← pre, Category.assoc, Category.assoc, h, comp_zero, comp_zero]
  have part (i x : SimpleClass C) : closeBlock p (q x) ((F i).app (i.rep ⊗ x.rep)) = 0 := by
    by_cases hx : x = u
    · subst x
      simp [qu, closeBlock, block, tensorRightHomEquiv, monoidalComp]
    · apply closeBlock_zero
      let : Simple (x.repᘁ : C) := simple_rightDual k _
      let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
      intro f
      by_contra hf
      let := (isIso_iff_nonzero f).mpr hf
      let := RightRigidCategory.rightDual (𝟙_ C)
      let e : x.rep ≅ 𝟙_ C := p.iso.app x.rep ≪≫ dualIso (asIso f) ≪≫
        rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit
      exact hx ((SimpleClass.eq_fusionUnitClass_iff k).mpr ⟨e⟩)
  have diag (i : SimpleClass C) : leftQuantumTrace
      ((biproduct.ι W i ≫ t.f ≫ biproduct.π W i) ≫ p.iso.hom.app (W i)) = 0 := by
    have tsum (f : SimpleClass C → (W i ⟶ W i)) :
        leftQuantumTrace ((∑ x, f x) ≫ p.iso.hom.app (W i)) =
        ∑ x, leftQuantumTrace (f x ≫ p.iso.hom.app (W i)) := by
      apply End.ext
      simp [leftQuantumTrace, sum_whiskerRight, Preadditive.comp_sum, Preadditive.sum_comp]
    rw [show biproduct.ι W i ≫ t.f ≫ biproduct.π W i = _ from diagonal_eq_sum k t i, tsum]
    apply Finset.sum_eq_zero
    intro x _
    apply End.ext
    rw [pivotalTrace_close_right]
    let L := i.rep ⊗ V
    calc
      _ = η_ L (Lᘁ) ≫ closeBlock p (q x) ((F i).app (i.rep ⊗ x.rep)) ▷ (Lᘁ : C) ≫ pivotalCap p L := by
        dsimp only [closeBlock, pivotalCap, L, W, q, F]; monoidal
      _ = 0 := by rw [part]; simp
  have total : (∑ i, biproduct.π W i ≫ biproduct.ι W i) ≫ t.f = t.f := by
    rw [biproduct.total, Category.id_comp]
  have tsum (f : SimpleClass C → (inductionEnd V ⟶ (doubleDual C).obj (inductionEnd V))) :
      leftQuantumTrace (∑ i, f i) = ∑ i, leftQuantumTrace (f i) := by
    apply End.ext
    simp [leftQuantumTrace, sum_whiskerRight, Preadditive.sum_comp, Preadditive.comp_sum]
  have hz : leftQuantumTrace (t.f ≫ p.iso.hom.app (inductionEnd V)) = 0 := by
    rw [← total, Preadditive.sum_comp, Preadditive.sum_comp, tsum]
    apply Finset.sum_eq_zero
    intro i _
    rw [Category.assoc, Category.assoc, leftQuantumTrace_cyclic]
    have hn : biproduct.π W i ≫ p.iso.hom.app (W i) =
        p.iso.hom.app (inductionEnd V) ≫ (doubleDual C).map (biproduct.π W i) :=
      p.iso.hom.naturality (biproduct.π W i)
    simpa only [Category.assoc, hn] using diag i
  exact (congrArg (TensorCategory.unitEndEquiv (k := k) (C := C)).symm hz).trans (map_zero _)


/-- The trace of a central endomorphism of an induced simple equals the
spherical global dimension times the pivotal trace of its unit coefficient. -/
theorem markovTrace_simple (p : PivotalStructure C) (hs : p.IsSpherical) {V : C} [Simple V]
    (t : centralInductionObj k V ⟶ centralInductionObj k V) :
    quantumDimension k (t.f ≫ p.iso.hom.app (inductionEnd V)) =
      (∑ i : SimpleClass C, pivotalDimension k p i.rep ^ 2) *
      quantumDimension k ((FusionCenter.endCounitSection k V ≫ t.f ≫ endCounit k V) ≫ p.iso.hom.app V) := by
  let Z := centralInductionObj k V
  let tf : inductionEnd V ⟶ inductionEnd V := t.f
  let s := FusionCenter.endCounitSection k V
  let e := endCounit k V
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k (s ≫ t.f ≫ e)
  have he : s ≫ e = 𝟙 V := FusionCenter.endCounitSection_counit k V
  let z : Z ⟶ Z := t - c • 𝟙 Z
  have red : s ≫ z.f ≫ e = 0 := by
    change s ≫ (tf - c • 𝟙 (inductionEnd V)) ≫ e = 0
    rw [Preadditive.sub_comp, Preadditive.comp_sub, Linear.smul_comp, Category.id_comp,
      Linear.comp_smul, he, hc, sub_self]
  have zero := trace_eq_zero_of_unit_coefficient_zero k p z red
  have dZ : pivotalDimension k p (inductionEnd V) =
      (∑ i : SimpleClass C, pivotalDimension k p i.rep ^ 2) * pivotalDimension k p V := by
    unfold inductionEnd
    rw [pivotalDimension_biproduct, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [pivotalDimension_tensor, pivotalDimension_tensor]
    have dual : pivotalDimension k p (i.repᘁ : C) = pivotalDimension k p i.rep :=
      congrArg (TensorCategory.unitEndEquiv (k := k) (C := C)).symm (hs i.rep).symm
    rw [dual]; ring
  change quantumDimension k ((tf - c • 𝟙 (inductionEnd V)) ≫ p.iso.hom.app (inductionEnd V)) = 0 at zero
  rw [Preadditive.sub_comp, Linear.smul_comp, Category.id_comp] at zero
  change quantumDimensionLinear k _ (_ - _) = 0 at zero
  rw [map_sub, map_smul] at zero
  have ht := sub_eq_zero.mp zero
  change quantumDimension k (tf ≫ p.iso.hom.app (inductionEnd V)) = c * pivotalDimension k p (inductionEnd V) at ht
  change quantumDimension k (tf ≫ p.iso.hom.app (inductionEnd V)) = _ * quantumDimension k ((s ≫ t.f ≫ e) ≫ _)
  rw [ht, ← hc, Linear.smul_comp, Category.id_comp, dZ]
  change _ = _ * quantumDimensionLinear k V (c • _)
  rw [map_smul]
  change _ = _ * (c * pivotalDimension k p V)
  ring


section Ribbon
variable {D : Type*} [Category* D] [Abelian D] [Linear ℂ D] [MonoidalCategory D]
  [RigidCategory D] [MonoidalPreadditive D] [IsFusionCategory ℂ D]
  [RigidCategory (Center D)] [IsFusionCategory ℂ (Center D)]

/-- The scalar ribbon trace on the center equals the scalar pivotal trace of
the underlying endomorphism. -/
theorem ribbonTrace_eq_underlying (p : PivotalStructure D) (r : RibbonStructure (Center D))
    (ht : CenterTwistInducedBy p r.toBraidingTwist) {Z : Center D} (t : Z ⟶ Z) :
    ribbonTrace ℂ r Z t = quantumDimension ℂ (t.f ≫ p.iso.hom.app Z.1) := by
  let a := ribbonTrace ℂ r Z t
  have hz := (TensorCategory.unitEndEquiv (k := ℂ) (C := Center D)).apply_symm_apply (r.trace t)
  change algebraMap ℂ (End (𝟙_ (Center D))) a = r.trace t at hz
  rw [Algebra.algebraMap_eq_smul_one] at hz
  have e := (congrArg (fun z : End (𝟙_ (Center D)) => z.asHom.f) hz).trans
    (forget_center_ribbonTrace p r ht t)
  apply (TensorCategory.unitEndEquiv (k := ℂ) (C := D)).injective
  change _ = (TensorCategory.unitEndEquiv (k := ℂ) (C := D))
    ((TensorCategory.unitEndEquiv (k := ℂ) (C := D)).symm _)
  rw [AlgEquiv.apply_symm_apply]
  change algebraMap ℂ (End (𝟙_ D)) a = _
  rw [Algebra.algebraMap_eq_smul_one]
  exact End.ext e

variable [Fintype (SimpleClass D)]

/-- Compute a ribbon trace on the induction of a simple by taking the
pivotal trace of its unit coefficient in the base category. -/
theorem ribbonMarkovTrace_simple (p : PivotalStructure D) (hs : p.IsSpherical)
    (r : RibbonStructure (Center D)) (ht : CenterTwistInducedBy p r.toBraidingTwist)
    {V : D} [Simple V] (t : centralInductionObj ℂ V ⟶ centralInductionObj ℂ V) :
    ribbonTrace ℂ r (centralInductionObj ℂ V) t =
      (∑ i : SimpleClass D, pivotalDimension ℂ p i.rep ^ 2) *
      quantumDimension ℂ ((FusionCenter.endCounitSection ℂ V ≫ t.f ≫ endCounit ℂ V) ≫ p.iso.hom.app V) :=
  (ribbonTrace_eq_underlying p r ht t).trans (markovTrace_simple ℂ p hs t)

end Ribbon

end CatLib.InductionTrace
