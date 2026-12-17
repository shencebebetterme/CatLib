/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:34:26 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.CharacterDNumber
public import CatLib.FusionCategory.Center.TransferRepresentation

/-! # Galois ratios for all central constituents of the induced unit

The argument uses a single nonzero functional on the constituent; its
multiplicity in the induced unit can be arbitrary.
-/

@[expose] public section
noncomputable section
namespace CatLib.InducedUnit
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits FusionCenter
open CharacterProjector
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- The global pivotal dimension divided by the underlying dimension of the
central constituent Z. -/
def centralSchurValue (p : PivotalStructure C) (Z : Center C) : ℂ :=
  (∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2) / pivotalDimension ℂ p Z.1

/-- Every Galois ratio of the central Schur value is an integral eigenvalue
of a transfer operator on the corresponding multiplicity space. -/
theorem centralSchurValue_integral_ratios (p : PivotalStructure C) (hs : p.IsSpherical)
    (Z : Center C) [Simple Z] {f : Z.1 ⟶ 𝟙_ C} (nf : f ≠ 0) (σ : ℂ ≃+* ℂ) :
    IsIntegral ℤ (centralSchurValue p Z / σ (centralSchurValue p Z)) := by
  let := FusionCategory.ofExisting ℂ C
  classical
  let D := ∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2
  let d := pivotalDimension ℂ p Z.1
  change IsIntegral ℤ ((D/d) / σ (D/d))
  by_cases nd : d = 0
  · simp [nd, isIntegral_zero]
  obtain ⟨B,sb,⟨g,ng,eg⟩,db⟩ := exists_pivotal_galois_constituent p hs σ
  let := sb
  obtain ⟨c,hc⟩ := endomorphism_simple_eq_smul_id ℂ (monodromyLoop p Z B)
  have eig : transfer p B.1 Z f = c • f := by
    rw [← monodromyLoop_comp_functional, ← hc]
    change (c • 𝟙 Z.1) ≫ f = _
    rw [Linear.smul_comp, Category.id_comp]
  have eq := transfer_evaluation_symmetry p Z B nf ng eig (eg Z.1)
  change c * d = σ ((pivotalCharacter p) (GrothendieckRing.of Z.1)) * _ at eq
  rw [pivotalCharacter_of, db] at eq
  change c * d = σ d * (D / σ D) at eq
  have nD : D ≠ 0 := sphericalGlobalDimension_ne_zero p hs
  have val : c = (D/d) / σ (D/d) := by
    rw [map_div₀]
    field_simp [nd,nD] at eq ⊢
    linear_combination eq
  exact val ▸ transfer_eigenvalue_isIntegral p Z B.1 nf eig

end CatLib.InducedUnit
