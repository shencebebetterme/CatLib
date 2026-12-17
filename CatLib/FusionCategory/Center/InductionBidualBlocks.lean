/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:04:34 +08:00
-/
module

public import CatLib.FusionCategory.Center.InductionBidualPairing
public import CatLib.CategoryTheory.Monoidal.Duality.DoubleRightDual

/-! # The bidual isomorphism on central induction (EGNO 9.3.1) -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory MonoidalCategory Limits
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false
attribute [local instance 2000] RightRigidCategory.rightDual


variable (k : Type*) [Field k] [IsAlgClosed k]
  {C : Type*} [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsMultifusionCategory k C] [Fintype (SimpleClass C)]
attribute [local instance] Abelian.hasFiniteBiproducts

/-- Put the summands of the end at the unit in the form X ⊗ X*. -/
def unitSummandIso (i : SimpleClass C) :
    (i.rep ⊗ (𝟙_ C)) ⊗ (i.repᘁ : C) ≅ i.rep ⊗ (i.repᘁ : C) :=
  whiskerRightIso (ρ_ i.rep) _

/-- Inclusion of a unit-free conjugate summand. -/
def unitSummandι (i : SimpleClass C) : i.rep ⊗ (i.repᘁ : C) ⟶ inductionEnd (𝟙_ C) :=
  (unitSummandIso i).inv ≫ biproduct.ι (fun i : SimpleClass C => (i.rep ⊗ (𝟙_ C)) ⊗ i.repᘁ) i

/-- Projection onto a unit-free conjugate summand. -/
def unitSummandπ (i : SimpleClass C) : inductionEnd (𝟙_ C) ⟶ i.rep ⊗ (i.repᘁ : C) :=
  biproduct.π (fun i : SimpleClass C => (i.rep ⊗ (𝟙_ C)) ⊗ i.repᘁ) i ≫ (unitSummandIso i).hom

/-- Contracting the projected crossing against the product dual amounts to
evaluating the input family at the double dual of the output label. -/
private theorem contraction {U : C} (f : U ⟶ inductionEnd (𝟙_ C)) (j : SimpleClass C) :
    let A := j.rep
    let B := (Aᘁ : C)
    let D := (Bᘁ : C)
    let T := D ⊗ B
    f ▷ T ≫ ((centralInductionObj k (𝟙_ C)).2.β T).hom ≫ T ◁ unitSummandπ j ≫ (conjugatePairing A).evaluation' =
      (α_ U D B).inv ≫ ((inductionEndEquiv k U (𝟙_ C) f).app D ≫ (ρ_ D).hom) ▷ B ≫ ε_ B D := by
  intro A B D T
  change f ▷ T ≫ (endCrossingIso k T (𝟙_ C)).hom ≫ T ◁ (_ ≫ _) ≫ _ = _
  rw [whiskerLeft_comp, Category.assoc, ← Category.assoc (f ▷ T), ← Category.assoc (f ▷ T ≫ _)]
  rw [Category.assoc (f ▷ T) _ (T ◁ _)]
  erw [endCrossing_projection k (𝟙_ C) T f j]
  dsimp only [unitSummandIso, whiskerRightIso, Iso.trans_hom]
  simpa only [Category.assoc] using conjugateProjection_evaluation A (inductionEndEquiv k U (𝟙_ C) f)

private theorem family_at {U : C} (f : U ⟶ inductionEnd (𝟙_ C)) (j : SimpleClass C)
    (s : j.rep ≅ (doubleDual C).obj j.rep) :
    let F := inductionEndEquiv k U (𝟙_ C) f
    F.app ((doubleDual C).obj j.rep) ≫ (ρ_ _).hom =
      U ◁ s.inv ≫ F.app j.rep ≫ (ρ_ _).hom ≫ s.hom := by
  intro F
  have n := F.naturality s.hom
  change U ◁ s.hom ≫ _ = _ ≫ s.hom ▷ (𝟙_ C) at n
  apply (cancel_epi (U ◁ s.hom)).1
  rw [← Category.assoc, n, Category.assoc, rightUnitor_naturality, ← Category.assoc (U ◁ s.hom),
    ← whiskerLeft_comp, s.hom_inv_id, whiskerLeft_id, Category.id_comp]

private theorem component_same (j : SimpleClass C) :
    (inductionEndEquiv k _ (𝟙_ C) (unitSummandι j)).app j.rep ≫ (ρ_ _).hom =
      (α_ j.rep (j.repᘁ : C) j.rep).hom ≫ j.rep ◁ ε_ j.rep (j.repᘁ) ≫ (ρ_ j.rep).hom := by
  rw [inductionEndEquiv_app_rep]
  change (tensorRightHomEquiv _ _ _ _).symm (((unitSummandIso j).inv ≫ biproduct.ι (fun i : SimpleClass C => (i.rep ⊗ (𝟙_ C)) ⊗ i.repᘁ) j) ≫ biproduct.π (fun i : SimpleClass C => (i.rep ⊗ (𝟙_ C)) ⊗ i.repᘁ) j) ≫ _ = _
  rw [Category.assoc, biproduct.ι_π_self, Category.comp_id]
  dsimp only [unitSummandIso, whiskerRightIso, tensorRightHomEquiv, Equiv.coe_fn_symm_mk]
  monoidal

private theorem component_other {i j : SimpleClass C} (ne : i ≠ j) :
    (inductionEndEquiv k _ (𝟙_ C) (unitSummandι i)).app j.rep = 0 := by
  rw [inductionEndEquiv_app_rep]
  change (tensorRightHomEquiv _ _ _ _).symm (((unitSummandIso i).inv ≫ biproduct.ι (fun i : SimpleClass C => (i.rep ⊗ (𝟙_ C)) ⊗ i.repᘁ) i) ≫ biproduct.π (fun i : SimpleClass C => (i.rep ⊗ (𝟙_ C)) ⊗ i.repᘁ) j) = 0
  simp [ne, tensorRightHomEquiv]

/-- Distinct simple summands have zero matrix coefficient in the Drinfeld
isomorphism of the induced unit. -/
theorem induction_unit_drinfeld_offDiagonal {i j : SimpleClass C} (ne : i ≠ j)
    (s : j.rep ≅ (doubleDual C).obj j.rep) :
    unitSummandι i ≫ centerDrinfeld (centralInductionObj k (𝟙_ C)) ≫ (doubleDual C).map (unitSummandπ j) = 0 := by
  let Z := centralInductionObj k (𝟙_ C)
  let q := conjugatePairing j.rep
  let e := rightDualTensorIso j.rep (j.repᘁ : C)
  apply bidual_hom_ext e
  have d := centerDrinfeld_entry Z q (unitSummandι i) (unitSummandπ j)
  rw [Category.assoc (unitSummandι i), Category.assoc (centerDrinfeld _)]
  erw [d, contraction, family_at k (unitSummandι i) j s, component_other k ne]
  simp

/-- On X ⊗ X*, the Drinfeld isomorphism is the tensor of any bidual
comparison on X with the inverse dual comparison on X*. -/
theorem induction_unit_drinfeld_diagonal (i : SimpleClass C)
    (s : i.rep ≅ (doubleDual C).obj i.rep) :
    unitSummandι i ≫ centerDrinfeld (centralInductionObj k (𝟙_ C)) ≫ (doubleDual C).map (unitSummandπ i) =
      (s.hom ⊗ₘ s.invᘁ) ≫ (doubleDualTensor i.rep (i.repᘁ : C)).hom := by
  let Z := centralInductionObj k (𝟙_ C)
  let e := rightDualTensorIso i.rep (i.repᘁ : C)
  apply bidual_hom_ext e
  have d := centerDrinfeld_entry Z (conjugatePairing i.rep) (unitSummandι i) (unitSummandπ i)
  rw [Category.assoc (unitSummandι i), Category.assoc (centerDrinfeld _)]
  erw [d, contraction, family_at k (unitSummandι i) i s, conjugateLift_evaluation s]
  rw [← Category.assoc ((inductionEndEquiv k _ _ (unitSummandι i)).app i.rep), component_same k, Category.assoc]
  simp only [Category.assoc]

attribute [local instance] centerRigid

/-- EGNO 9.3.1. The block-diagonal map is an isomorphism in the center.
Its matrix is specified for any choice of bidual comparisons on the simple
objects, including the restriction of an arbitrary natural isomorphism.
The induction end here is written with summands X ⊗ X*. -/
theorem exists_inductionUnit_bidualIso
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep) :
    let I := centralInductionObj k (𝟙_ C)
    ∃ d : I ≅ (doubleDual (Center C)).obj I,
      (∀ i : SimpleClass C, unitSummandι i ≫ d.hom.f ≫ (doubleDual C).map (unitSummandπ i) =
        ((s i).hom ⊗ₘ (s i).invᘁ) ≫ (doubleDualTensor i.rep (i.repᘁ : C)).hom) ∧
      ∀ i j : SimpleClass C, i ≠ j →
        unitSummandι i ≫ d.hom.f ≫ (doubleDual C).map (unitSummandπ j) = 0 := by
  intro I
  refine ⟨drinfeldIso I, ?_, ?_⟩
  · intro i
    rw [centerDrinfeldIso_underlying]
    exact induction_unit_drinfeld_diagonal k i (s i)
  · intro i j ne
    rw [centerDrinfeldIso_underlying]
    exact induction_unit_drinfeld_offDiagonal k ne (s j)

section DualLabel

variable {B : Type*} [Category* B] [MonoidalCategory B] [RightRigidCategory B]

/-- Taking the inverse mate of a specified bidual lift on the right factor.
This expresses the same conjugate block with its label on the right, as in (9.7). -/
def liftOfDualLift {A : B} (t : (Aᘁ : B) ≅ (doubleDual B).obj (Aᘁ : B)) :
    A ≅ (doubleDual B).obj A := by
  let D := (doubleDual B).obj A
  let f := (rightAdjointMateEquiv A D).symm t.inv
  let g := (rightAdjointMateEquiv D A).symm t.hom
  have hf : fᘁ = t.inv := (rightAdjointMateEquiv_apply f).symm.trans ((rightAdjointMateEquiv A D).apply_symm_apply _)
  have hg : gᘁ = t.hom := (rightAdjointMateEquiv_apply g).symm.trans ((rightAdjointMateEquiv D A).apply_symm_apply _)
  refine ⟨f, g, (rightAdjointMateEquiv A A).injective ?_, (rightAdjointMateEquiv D D).injective ?_⟩
  · simp only [rightAdjointMateEquiv_apply, comp_rightAdjointMate, hf, hg, Iso.hom_inv_id, rightAdjointMate_id]
  · simp only [rightAdjointMateEquiv_apply, comp_rightAdjointMate, hf, hg, Iso.inv_hom_id]
    exact (rightAdjointMate_id (X := D)).symm

@[simp] theorem liftOfDualLift_inv_mate {A : B} (t : (Aᘁ : B) ≅ (doubleDual B).obj (Aᘁ : B)) :
    (liftOfDualLift t).invᘁ = t.hom := by
  change ((rightAdjointMateEquiv _ _).symm t.hom)ᘁ = _
  rw [← rightAdjointMateEquiv_apply, Equiv.apply_symm_apply]

end DualLabel

/-- Formula (9.7) for a natural isomorphism φ, with the index X on the
right of the tensor product. In these coordinates X = A*, and A is its
specified left dual. No monoidality condition on φ is imposed. -/
theorem inductionUnit_bidualIso_of_naturalIso (φ : 𝟭 C ≅ doubleDual C) :
    let I := centralInductionObj k (𝟙_ C)
    ∃ d : I ≅ (doubleDual (Center C)).obj I,
      (∀ i : SimpleClass C, unitSummandι i ≫ d.hom.f ≫ (doubleDual C).map (unitSummandπ i) =
        ((liftOfDualLift (φ.app (i.repᘁ : C))).hom ⊗ₘ φ.hom.app (i.repᘁ : C)) ≫
          (doubleDualTensor i.rep (i.repᘁ : C)).hom) ∧
      ∀ i j : SimpleClass C, i ≠ j →
        unitSummandι i ≫ d.hom.f ≫ (doubleDual C).map (unitSummandπ j) = 0 := by
  obtain ⟨d, diag, off⟩ := exists_inductionUnit_bidualIso k (fun i => liftOfDualLift (φ.app (i.repᘁ : C)))
  exact ⟨d, fun i => by simpa only [liftOfDualLift_inv_mate, Iso.app_hom] using diag i, off⟩

end CatLib.FusionCenter
