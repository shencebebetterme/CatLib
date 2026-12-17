/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 21:38:32 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FixedBlocks
public import CatLib.FusionCategory.IsotypicBasis
public import CatLib.Modular.OrientedHopfLink
public import CatLib.FusionCategory.Center.SphericalModularity
public import CatLib.FusionCategory.Center.DimensionSquare
public import CatLib.CategoryTheory.Monoidal.Duality.RigidLinear
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import CatLib.TensorCategory.Pivotal.PivotalIntegrality

/-! # Resolving an inverse trace edge by a meridian

In Lemma 5.2 of Hexagon 2612.01644v2, bend a pair of dual rectangular
bases around the right dual of the input. The resulting endomorphism
is the unit projector. In a modular category the unnormalized sum of
meridians is this projector times the global dimension.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory FusionCenter Semisimple Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false

section General
variable (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    (p : PivotalStructure C) {X Y : C} {ι : Type*} [Fintype ι]

def bendEquiv (X Y : C) : (X ⟶ Y) ≃ₗ[k] (𝟙_ C ⟶ Y ⊗ (Xᘁ : C)) :=
  Linear.homCongr k (λ_ X).symm (Iso.refl Y) ≪≫ₗ
    tensorRightHomLinearEquiv k (𝟙_ C) X (Xᘁ : C) Y

theorem bendEquiv_apply (f : X ⟶ Y) : bendEquiv k X Y f = bent f := by
  change tensorRightHomEquiv (𝟙_ C) X (Xᘁ : C) Y (((λ_ X).hom ≫ f) ≫ 𝟙 Y) = _
  change (ρ_ (𝟙_ C)).inv ≫ (𝟙_ C) ◁ η_ X (Xᘁ) ≫ (α_ (𝟙_ C) X (Xᘁ : C)).inv ≫
    (((λ_ X).hom ≫ f) ≫ 𝟙 Y) ▷ (Xᘁ : C) = η_ X (Xᘁ) ≫ f ▷ (Xᘁ : C)
  monoidal

/-- The opposite map is bent into a row using the pivotal cap. -/
def bentRow {E : Type*} [Category* E] [MonoidalCategory E] [RightRigidCategory E]
    (p : PivotalStructure E) {X Y : E} (g : Y ⟶ X) : Y ⊗ (Xᘁ : E) ⟶ 𝟙_ E :=
  g ▷ (Xᘁ : E) ≫ pivotalCap p X

theorem bent_comp_row (f : X ⟶ Y) (g : Y ⟶ X) :
    bent f ≫ bentRow p g = comparisonTrace k p.iso X (f ≫ g) • 𝟙 (𝟙_ C) := by
  change _ = quantumDimension k ((f ≫ g) ≫ p.iso.hom.app X) • 𝟙 (𝟙_ C)
  rw [← quantumDimension_asHom k]
  dsimp only [bent, bentRow, pivotalCap, leftQuantumTrace]
  simp only [comp_whiskerRight, Category.assoc]

variable [IsAlgClosed k]

/-- Joining the two slots of one edge inserts precisely the unit
isotypic projector, with no scalar depending on the Hom dimension. -/
theorem inverseTrace_projector (b : Basis ι k (X ⟶ Y)) (g : ι → (Y ⟶ X))
    (dual : ∀ f j, comparisonTrace k p.iso X (f ≫ g j) = b.repr f j) :
    ∑ j, bentRow p (g j) ≫ bent (b j) =
      (simpleSupportProjector k (· = fusionUnitClass k)).app (Y ⊗ (Xᘁ : C)) := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  let e := bendEquiv k X Y
  have h : ∀ (f : 𝟙_ C ⟶ Y ⊗ (Xᘁ : C)) j,
      f ≫ bentRow p (g j) = (b.map e).repr f j • 𝟙 (𝟙_ C) := by
    intro a j
    obtain ⟨f, rfl⟩ := e.surjective a
    rw [Basis.map_repr, LinearEquiv.trans_apply, e.symm_apply_apply, show e f = bent f from bendEquiv_apply k f,
      bent_comp_row k, dual]
  have h' := isotypicProjector_of_dualBasis k (b.map e) (fun j ↦ bentRow p (g j)) h
  simp only [Basis.map_apply, e, bendEquiv_apply] at h'
  exact h'

omit [IsAlgClosed k] in
/-- When joining two separate diagrams the column is unchanged, so
the unit projector can be omitted on a spanning-tree edge. -/
theorem inverseTrace_tree (b : Basis ι k (X ⟶ Y)) (g : ι → (Y ⟶ X))
    (dual : ∀ f j, comparisonTrace k p.iso X (f ≫ g j) = b.repr f j)
    (a : 𝟙_ C ⟶ Y ⊗ (Xᘁ : C)) :
    a ≫ (∑ j, bentRow p (g j) ≫ bent (b j)) = a := by
  obtain ⟨f, rfl⟩ := (bendEquiv k X Y).surjective a
  rw [Preadditive.comp_sum]
  simp only [bendEquiv_apply, ← Category.assoc, bent_comp_row k, dual, Linear.smul_comp,
    Category.id_comp]
  simpa only [map_sum, map_smul, bendEquiv_apply] using
    congrArg (bendEquiv k X Y) (b.sum_repr f)

variable [Fintype (SimpleClass C)] [BraidedCategory C]
    (r : RibbonStructure C) (hm : r.IsModular k)

include hm in
theorem inverseTrace_meridian (b : Basis ι k (X ⟶ Y)) (g : ι → (Y ⟶ X))
    (dual : ∀ f j, comparisonTrace k p.iso X (f ≫ g j) = b.repr f j) :
    (∑ i : SimpleClass C, ribbonSimpleDimensionOver k r i ^ 2) •
      (∑ j, bentRow p (g j) ≫ bent (b j)) =
    weightedEncircling k r (ribbonSimpleDimensionOver k r) (Y ⊗ (Xᘁ : C)) := by
  rw [inverseTrace_projector k p b g dual]
  apply hom_ext_from_simple k
  intro i a
  rw [Linear.comp_smul, comp_simpleSupportProjector, weightedEncircling_naturality,
    dimension_encircling k r hm]
  split <;> simp

/-- Resolution of each rectangular inverse trace edge with scalar `D`. -/
def MeridianExpansion (D : k) : Prop :=
  ∀ ⦃X Y : C⦄ ⦃n : ℕ⦄ (b : Basis (Fin n) k (X ⟶ Y)),
    ∃ g : Fin n → (Y ⟶ X),
      (∀ f j, comparisonTrace k r.toBraidingTwist.toPivotal.iso X (f ≫ g j) = b.repr f j) ∧
      D • (∑ j, bentRow r.toBraidingTwist.toPivotal (g j) ≫ bent (b j)) =
        weightedEncircling k r (ribbonSimpleDimensionOver k r) (Y ⊗ (Xᘁ : C))

include hm in
theorem meridianExpansion_of_modular {D : k}
    (hd : ∑ i : SimpleClass C, ribbonTrace k r i.rep (𝟙 _) ^ 2 = D) :
    MeridianExpansion k r D := by
  intro X Y n b
  choose g hg using fun j ↦ BlockNorm.exists_trace_test r.toBraidingTwist.toPivotal (b.coord j)
  have h : ∀ f j, comparisonTrace k r.toBraidingTwist.toPivotal.iso X (f ≫ g j) = b.repr f j :=
    fun f j ↦ hg j f
  refine ⟨g, h, ?_⟩
  simp only [ribbonTrace_id_eq_ribbonSimpleDimensionOver] at hd
  rw [← hd]
  exact inverseTrace_meridian k _ r hm b g h

open BraidedCategory in
/-- A linear closing operation that is integral on all of the resolved
meridians is integral on the scaled edge. -/
theorem MeridianExpansion.integral_edge {D : k} (h : MeridianExpansion k r D)
    {n : ℕ} (b : Basis (Fin n) k (X ⟶ Y))
    (L : (Y ⊗ (Xᘁ : C) ⟶ Y ⊗ (Xᘁ : C)) →ₗ[k] k)
    (links : ∀ j : SimpleClass C, IsIntegral ℤ (L (pivotalPartialRight
      r.toBraidingTwist.toPivotal (doubleBraiding (Y ⊗ (Xᘁ : C)) j.rep).hom))) :
    ∃ g : Fin n → (Y ⟶ X),
      (∀ f j, comparisonTrace k r.toBraidingTwist.toPivotal.iso X (f ≫ g j) = b.repr f j) ∧
      IsIntegral ℤ (D * L (∑ j, bentRow r.toBraidingTwist.toPivotal (g j) ≫ bent (b j))) := by
  obtain ⟨g, dual, hg⟩ := h b
  refine ⟨g, dual, ?_⟩
  rw [← smul_eq_mul, ← map_smul, hg, weightedEncircling, map_sum]
  refine IsIntegral.sum _ fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul]
  exact (pivotalDimension_isIntegral k r.toBraidingTwist.toPivotal j.rep).mul (links j)

end General

attribute [local instance] centerRigid

/-- In the spherical center the scalar clearing every meridian is
exactly the square of the original global dimension. -/
theorem center_inverseTrace_meridian {C : Type*} [Category* C] [FusionCategory ℂ C]
    [Fintype (SimpleClass C)] [Fintype (SimpleClass (Center C))]
    (p : PivotalStructure C) (hs : p.IsSpherical) :
    letI := FusionCategory.center ℂ C
    MeridianExpansion ℂ (ribbonCenterOfSpherical ℂ p hs)
      ((∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2) ^ 2) := by
  let := FusionCategory.center ℂ C
  exact meridianExpansion_of_modular ℂ _ (centerRibbon_isModular p hs)
    (center_ribbon_globalDimension_square p _ (centerBraidingTwist_induced p)
      (fun i ↦ congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm (hs i.rep).symm))

end CatLib.Frobenius
