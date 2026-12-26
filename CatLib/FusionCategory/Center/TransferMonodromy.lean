/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:09:32 +08:00
-/
module

public import CatLib.FusionCategory.Center.Abelian
public import CatLib.FusionCategory.Center.FormalCodegreeTransfer
public import CatLib.FusionCategory.Center.Pivotal
public import CatLib.FusionCategory.Center.TraceUnit
public import CatLib.TensorCategory.Pivotal.PivotalIntegrality

/-! # Evaluating a central strand on a transfer eigenfunctional

The pivotal trace of a double braiding is symmetric in its two labels.
Closing just one of the strands recovers its transfer action on every
functional of the underlying object.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open scoped MonoidalCategory
namespace CatLib.FusionCenter
set_option backward.isDefEq.respectTransparency false
attribute [local instance] centerRigid

variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]

/-- The partial pivotal trace over the right tensor factor. -/
def pivotalPartialRight (p : PivotalStructure C) {Z V : C} (a : Z ⊗ V ⟶ Z ⊗ V) : Z ⟶ Z :=
  (ρ_ Z).inv ≫ Z ◁ η_ V (Vᘁ) ≫ (α_ Z V (Vᘁ : C)).inv ≫ a ▷ (Vᘁ : C) ≫
    (α_ Z V (Vᘁ : C)).hom ≫ Z ◁ pivotalCap p V ≫ (ρ_ Z).hom

/-- Partial pivotal trace commutes with left tensoring. -/
theorem pivotalPartialRight_whiskerLeft (p : PivotalStructure C) (X : C) {A Y : C} (m : A ⊗ Y ⟶ A ⊗ Y) :
    pivotalPartialRight p ((α_ X A Y).hom ≫ X ◁ m ≫ (α_ X A Y).inv) = X ◁ pivotalPartialRight p m := by
  unfold pivotalPartialRight
  monoidal

/-- Closing the right strand of a scalar identity multiplies its scalar by
the pivotal dimension of that strand. -/
theorem pivotalPartialRight_scalar
    [Abelian C] [Linear ℂ C] [MonoidalPreadditive C] [IsFusionCategory ℂ C]
    (p : PivotalStructure C) (Z V : C) (c : ℂ) :
    pivotalPartialRight p (c • 𝟙 (Z ⊗ V)) = (c * pivotalDimension ℂ p V) • 𝟙 Z := by
  have circle : η_ V (Vᘁ) ≫ pivotalCap p V = pivotalDimension ℂ p V • 𝟙 _ :=
    quantumDimension_asHom ℂ (p.iso.hom.app V)
  simp only [pivotalPartialRight, MonoidalLinear.smul_whiskerRight, id_whiskerRight,
    Linear.smul_comp, Linear.comp_smul, Category.id_comp, Iso.inv_hom_id_assoc,
    ← whiskerLeft_comp_assoc, circle, MonoidalLinear.whiskerLeft_smul,
    whiskerLeft_id, Iso.inv_hom_id, smul_smul]

/-- The central endomorphism given by passing a loop labelled by V around Z. -/
def monodromyLoop (p : PivotalStructure C) (Z V : Center C) : Z ⟶ Z :=
  pivotalPartialRight (centerPivotal p) ((β_ Z V).hom ≫ (β_ V Z).hom)

/-- Closing the last strand preserves naturality in the first strand. -/
theorem pivotalPartialRight_naturality (p : PivotalStructure C) (W : C)
    {X Y : C} (f : X ⟶ Y) (a : X ⊗ W ⟶ X ⊗ W) (b : Y ⊗ W ⟶ Y ⊗ W)
    (slide : f ▷ W ≫ b = a ≫ f ▷ W) :
    f ≫ pivotalPartialRight p b = pivotalPartialRight p a ≫ f := by
  dsimp only [pivotalPartialRight]
  simp only [Category.assoc]
  rw [rightUnitor_inv_naturality_assoc f,←whisker_exchange_assoc f (η_ W (Wᘁ : C)),
    associator_inv_naturality_left_assoc f,←comp_whiskerRight_assoc,slide,comp_whiskerRight_assoc,
    associator_naturality_left_assoc f,←whisker_exchange_assoc f (pivotalCap p W),rightUnitor_naturality]

/-- A loop of fixed central color around a moving central object is natural
in that object. -/
def monodromyLoopNat (p : PivotalStructure C) (W : Center C) : 𝟭 (Center C) ⟶ 𝟭 (Center C) where
  app Z := monodromyLoop p Z W
  naturality {X Y} f := pivotalPartialRight_naturality (centerPivotal p) W f _ _ (by simp)

theorem monodromyLoop_underlying (p : PivotalStructure C) (Z V : Center C) :
    (monodromyLoop p Z V).f = pivotalPartialRight p ((Z.2.β V.1).hom ≫ (V.2.β Z.1).hom) := by
  simp only [monodromyLoop, pivotalPartialRight, Center.comp_f, Center.rightUnitor_inv_f,
    Center.rightUnitor_hom_f, Center.associator_inv_f, Center.associator_hom_f,
    Center.whiskerLeft_f, Center.whiskerRight_f]
  rfl

/-- Following the monodromy loop by a functional removes the second crossing
by naturality. The remaining diagram is the transfer of the functional. -/
theorem monodromyLoop_comp_functional (p : PivotalStructure C) (Z V : Center C)
    (f : Z.1 ⟶ 𝟙_ C) : (monodromyLoop p Z V).f ≫ f = transfer p V.1 Z f := by
  rw [monodromyLoop_underlying]
  let E := (V.1ᘁ : C)
  let v := pivotalCap p V.1
  have h : (V.2.β Z.1).hom ≫ f ▷ V.1 = V.1 ◁ f ≫ (ρ_ V.1).hom ≫ (λ_ V.1).inv := by
    rw [← V.2.naturality, HalfBraiding.β_unit_hom]
  calc
    _ = 𝟙 Z.1 ⊗≫ Z.1 ◁ η_ V.1 E ⊗≫ ((Z.2.β V.1).hom ≫ (V.2.β Z.1).hom) ▷ E ⊗≫
        (Z.1 ◁ v ≫ f ▷ (𝟙_ C)) ⊗≫ 𝟙 (𝟙_ C) := by
      dsimp only [pivotalPartialRight, v, E]
      monoidal
    _ = 𝟙 Z.1 ⊗≫ Z.1 ◁ η_ V.1 E ⊗≫ (Z.2.β V.1).hom ▷ E ⊗≫
        ((V.2.β Z.1).hom ≫ f ▷ V.1) ▷ E ⊗≫ (𝟙_ C) ◁ v ⊗≫ 𝟙 (𝟙_ C) := by
      rw [whisker_exchange]
      monoidal
    _ = _ := by rw [h]; dsimp only [transfer, closeStrand, E, v]; monoidal

/-- Closing both strands of `a` at once equals taking the pivotal partial trace over `V`
and then closing the remaining strand `Z`. -/
theorem trace_partial_right (p : PivotalStructure C) {Z V : C} (a : Z ⊗ V ⟶ Z ⊗ V) :
    leftQuantumTrace (a ≫ p.iso.hom.app (Z ⊗ V)) =
      leftQuantumTrace (pivotalPartialRight p a ≫ p.iso.hom.app Z) := by
  apply End.ext
  rw [pivotalTrace_close_right]
  change _ = η_ Z (Zᘁ) ≫ (pivotalPartialRight p a ≫ p.iso.hom.app Z) ▷ (Zᘁ : C) ≫ _
  dsimp only [pivotalPartialRight, pivotalCap]
  rw [comp_whiskerRight, Category.assoc]
  monoidal

private theorem trace_cyclic (p : PivotalStructure C) {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) :
    leftQuantumTrace ((f ≫ g) ≫ p.iso.hom.app X) =
      leftQuantumTrace ((g ≫ f) ≫ p.iso.hom.app Y) := by
  rw [Category.assoc, leftQuantumTrace_cyclic, Category.assoc, ← p.iso.hom.naturality, Category.assoc]
  rfl

/-- The scalar trace of monodromy is symmetric in the two central objects. -/
theorem monodromyLoop_trace_symmetric
    [Abelian C] [Linear ℂ C] [MonoidalPreadditive C] [IsFusionCategory ℂ C]
    (p : PivotalStructure C) (Z V : Center C) :
    underlyingPivotalTrace ℂ p Z (monodromyLoop p Z V) =
      underlyingPivotalTrace ℂ p V (monodromyLoop p V Z) := by
  apply congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm
  change leftQuantumTrace ((monodromyLoop p Z V).f ≫ _) = leftQuantumTrace ((monodromyLoop p V Z).f ≫ _)
  rw [monodromyLoop_underlying, monodromyLoop_underlying, ← trace_partial_right, ← trace_partial_right]
  exact trace_cyclic p _ _

/-- On a simple central object, a nonzero transfer eigenfunctional computes
the scalar of the corresponding monodromy loop. -/
theorem monodromyLoop_eq_eigenvalue
    [Abelian C] [Linear ℂ C] [MonoidalPreadditive C] [IsFusionCategory ℂ C]
    (p : PivotalStructure C) (Z V : Center C) [Simple Z] {f : Z.1 ⟶ 𝟙_ C} (hf : f ≠ 0)
    {x : ℂ} (hx : transfer p V.1 Z f = x • f) :
    monodromyLoop p Z V = x • 𝟙 Z := by
  obtain ⟨a, ha⟩ := endomorphism_simple_eq_smul_id ℂ (monodromyLoop p Z V)
  have h := (monodromyLoop_comp_functional p Z V f).trans hx
  rw [← ha] at h
  change (a • 𝟙 Z.1) ≫ f = x • f at h
  rw [Linear.smul_comp, Category.id_comp] at h
  exact ha.symm.trans (congrArg (· • 𝟙 Z) (smul_left_injective ℂ hf h))

/-- Reciprocity for the evaluations of two transfer eigencharacters, obtained
by closing the same pair of linked strands in either order. -/
theorem transfer_evaluation_symmetry
    [Abelian C] [Linear ℂ C] [MonoidalPreadditive C] [IsFusionCategory ℂ C]
    (p : PivotalStructure C) (Z V : Center C) [Simple Z] [Simple V]
    {f : Z.1 ⟶ 𝟙_ C} {g : V.1 ⟶ 𝟙_ C} (hf : f ≠ 0) (hg : g ≠ 0)
    {x y : ℂ} (hx : transfer p V.1 Z f = x • f) (hy : transfer p Z.1 V g = y • g) :
    x * pivotalDimension ℂ p Z.1 = y * pivotalDimension ℂ p V.1 := by
  have h := monodromyLoop_trace_symmetric p Z V
  rw [monodromyLoop_eq_eigenvalue p Z V hf hx, monodromyLoop_eq_eigenvalue p V Z hg hy,
    map_smul, map_smul] at h
  change x * quantumDimension ℂ (𝟙 Z.1 ≫ p.iso.hom.app Z.1) =
    y * quantumDimension ℂ (𝟙 V.1 ≫ p.iso.hom.app V.1) at h
  simpa only [Category.id_comp, quantumDimension, pivotalDimension, PivotalStructure.dim] using h

end CatLib.FusionCenter
