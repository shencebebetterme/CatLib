/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 08:20:38 +08:00
-/
module

public import CatLib.TensorCategory.Pivotal.DualTrace
public import CatLib.CategoryTheory.Monoidal.Duality.PairingsCoherence

/-! # Left and right pivotal traces

Both closures use the chosen right dual. The right trace of an endomorphism
is the left trace of its mate. Closing the identity recovers the pivotal
dimensions of the object and its right dual.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory
namespace CatLib
open FusionCenter
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]

/-- Tensor compatibility of a pivot forces its component on the tensor unit. -/
theorem pivotal_unit_component (p : PivotalStructure C) :
    p.iso.hom.app (𝟙_ C) = (doubleDualUnit (C := C)).hom := by
  let I := 𝟙_ C
  let a : I ≅ (doubleDual C).obj I := p.iso.app I
  let e := doubleDualUnit (C := C)
  have hp := p.iso.hom.naturality (λ_ I).hom
  change (λ_ I).hom ≫ a.hom = p.iso.hom.app (I ⊗ I) ≫ (doubleDual C).map (λ_ I).hom at hp
  rw [p.tensor] at hp
  have he := Pairings.lift_left_unitor a
  change (λ_ I).hom ≫ a.hom = ((e.hom ⊗ₘ a.hom) ≫
    (doubleDualTensor I I).hom) ≫ (doubleDual C).map (λ_ I).hom at he
  have h : (a.hom ⊗ₘ a.hom) = (e.hom ⊗ₘ a.hom) := by
    apply (cancel_mono ((doubleDualTensor I I).hom ≫ (doubleDual C).map (λ_ I).hom)).mp
    simpa only [a, I, Iso.app_hom, Functor.id_obj, Category.assoc] using hp.symm.trans he
  simp only [tensorHom_def] at h
  have hw := (cancel_mono (_ ◁ a.hom)).mp h
  change a.hom ▷ (𝟙_ C) = e.hom ▷ (𝟙_ C) at hw
  change a.hom = e.hom
  apply (cancel_epi (ρ_ I).hom).mp
  simpa only [rightUnitor_naturality] using hw =≫ (ρ_ _).hom

/-- The component of a pivot on a dual is its inverse mate. -/
theorem pivotal_dual_component (p : PivotalStructure C)
    (hp : p.iso.app (𝟙_ C) = doubleDualUnit) (V : C) :
    p.iso.hom.app (Vᘁ : C) = (p.iso.inv.app V)ᘁ := by
  let T := (Vᘁ : C)
  let x : V ≅ ((Vᘁ : C)ᘁ : C) := p.iso.app V
  let y : T ≅ ((Tᘁ : C)ᘁ : C) := p.iso.app T
  have hn : η_ V T ≫ p.iso.hom.app (V ⊗ T) =
      (doubleDualUnit (C := C)).hom ≫ (doubleDual C).map (η_ V T) := by
    have h := p.iso.hom.naturality (η_ V T)
    change _ = (p.iso.app (𝟙_ C)).hom ≫ _ at h
    rwa [hp] at h
  have cup : η_ V T ≫ V ◁ y.hom = η_ V T ≫ V ◁ x.invᘁ := by
    apply (cancel_mono (x.hom ▷ ((Tᘁ : C)ᘁ : C) ≫ (doubleDualTensor V T).hom)).mp
    rw [p.tensor] at hn
    have lift := lift_dual_cup (X := V) x
    change η_ V T ≫ (x.hom ⊗ₘ x.invᘁ) ≫ (doubleDualTensor V T).hom =
      (doubleDualUnit (C := C)).hom ≫ (doubleDual C).map (η_ V T) at lift
    rw [← lift] at hn
    change η_ V T ≫ (x.hom ⊗ₘ y.hom) ≫ (doubleDualTensor V T).hom =
      η_ V T ≫ (x.hom ⊗ₘ x.invᘁ) ≫ (doubleDualTensor V T).hom at hn
    simpa only [MonoidalCategory.tensorHom_def', Category.assoc] using hn
  apply (cancel_epi (ρ_ T).hom).mp
  apply (tensorLeftHomEquiv (𝟙_ C) V T _).injective
  change (λ_ _).inv ≫ η_ V T ▷ _ ≫ (α_ _ _ _).hom ≫ V ◁ ((ρ_ T).hom ≫ y.hom) =
    (λ_ _).inv ≫ η_ V T ▷ _ ≫ (α_ _ _ _).hom ≫ V ◁ ((ρ_ T).hom ≫ x.invᘁ)
  calc
    _ = η_ V T ≫ V ◁ y.hom := by monoidal
    _ = _ := by rw [cup]; monoidal

/-- Pivotal coevaluation for a counterclockwise rotation. -/
def rotationCup (p : PivotalStructure C) (X : C) : 𝟙_ C ⟶ (Xᘁ : C) ⊗ X :=
  η_ (Xᘁ : C) ((Xᘁ : C)ᘁ : C) ≫ (Xᘁ : C) ◁ p.iso.inv.app X

/-- The first bend in a pivotal rotation is dinatural in the moving strand. -/
theorem rotationCup_dinatural (p : PivotalStructure C) {X X' : C} (g : X ⟶ X') :
    rotationCup p X' ≫ gᘁ ▷ X' = rotationCup p X ≫ (Xᘁ : C) ◁ g := by
  have hn : (gᘁ)ᘁ ≫ p.iso.inv.app X' = p.iso.inv.app X ≫ g := p.iso.inv.naturality g
  dsimp only [rotationCup]
  rw [Category.assoc, whisker_exchange, ← Category.assoc, ← coevaluation_comp_rightAdjointMate,
    Category.assoc, ← whiskerLeft_comp, hn, whiskerLeft_comp, Category.assoc]

/-- The trace of an endomorphism with the chosen pivot. -/
def pivotalEndTrace (p : PivotalStructure C) {A : C} (f : A ⟶ A) : 𝟙_ C ⟶ 𝟙_ C :=
  (leftQuantumTrace (f ≫ p.iso.hom.app A)).asHom

theorem pivotalEndTrace_cyclic (p : PivotalStructure C) {A B : C} (f : A ⟶ B) (g : B ⟶ A) :
    pivotalEndTrace p (f ≫ g) = pivotalEndTrace p (g ≫ f) := by
  dsimp only [pivotalEndTrace]
  rw [Category.assoc, leftQuantumTrace_cyclic, Category.assoc, ← p.iso.hom.naturality f, Category.assoc]
  rfl

/-- The left pivotal trace closes the strand carrying the endomorphism using the pivot. -/
abbrev PivotalStructure.leftTrace (p : PivotalStructure C) {X : C} (f : X ⟶ X) :=
  pivotalEndTrace p f

/-- The right pivotal trace closes the same strand in the opposite direction. -/
def PivotalStructure.rightTrace (p : PivotalStructure C) {X : C} (f : X ⟶ X) :
    𝟙_ C ⟶ 𝟙_ C :=
  rotationCup p X ≫ (Xᘁ : C) ◁ f ≫ ε_ X (Xᘁ : C)

/-- Closing the dual endomorphism on the left computes the right trace. -/
theorem PivotalStructure.rightTrace_eq_leftTrace_mate (p : PivotalStructure C) {X : C}
    (f : X ⟶ X) : p.rightTrace f = p.leftTrace (rightAdjointMate f) := by
  let D := (Xᘁ : C)
  let B := (Dᘁ : C)
  let g : B ⟶ X := p.iso.inv.app X
  change (η_ D B ≫ D ◁ g) ≫ D ◁ f ≫ ε_ X D =
    η_ D B ≫ (fᘁ ≫ p.iso.hom.app D) ▷ B ≫ ε_ B (Bᘁ : C)
  rw [pivotal_dual_component p (Iso.ext (pivotal_unit_component p)) X]
  change _ = η_ D B ≫ (fᘁ ≫ gᘁ) ▷ B ≫ ε_ B (Bᘁ : C)
  simp only [comp_whiskerRight, Category.assoc]
  rw [rightAdjointMate_comp_evaluation g, ← whisker_exchange_assoc, rightAdjointMate_comp_evaluation f]

@[simp] theorem PivotalStructure.leftTrace_id (p : PivotalStructure C) (X : C) :
    p.leftTrace (𝟙 X) = (p.dim X).asHom := by
  simp [leftTrace, pivotalEndTrace, dim]

@[simp] theorem PivotalStructure.rightTrace_id (p : PivotalStructure C) (X : C) :
    p.rightTrace (𝟙 X) = (p.dim (Xᘁ : C)).asHom := by
  rw [rightTrace_eq_leftTrace_mate, rightAdjointMate_id, leftTrace_id]

/-- A pivotal structure is trace-spherical if both closures agree on every endomorphism. -/
def PivotalStructure.IsTraceSpherical (p : PivotalStructure C) : Prop :=
  ∀ ⦃X : C⦄ (f : X ⟶ X), p.leftTrace f = p.rightTrace f

/-- Applying trace sphericity to identities gives equality of dimensions on dual objects. -/
theorem PivotalStructure.IsTraceSpherical.isSpherical {p : PivotalStructure C}
    (h : p.IsTraceSpherical) : p.IsSpherical := fun X => End.ext (by simpa using h (𝟙 X))

end CatLib
