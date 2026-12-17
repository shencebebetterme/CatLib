/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:42:58 +08:00
-/
module

public import CatLib.RepresentationTheory.Projective.Regular

/-! # Recovering the subgroup from the degrees of the regular twisted module

Applying a homogeneous endomorphism to the regular unit gives an eigenvector
for every function on the ambient group. The delta functions determine
its weight, and hence the corresponding subgroup element (EGNO 7.12.24).
-/

@[expose] public section
noncomputable section
namespace CatLib.ProjectiveRep

open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open FiniteGroupRepresentations TannakaDuality.FiniteGroup
open scoped TensorProduct MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
universe u
variable {k G : Type u} [Field k] [Group G] [Fintype G] {L : Subgroup G}
    {ψ : L → L → kˣ} (hψ : IsSubgroupAlgebraCochain (fun _ _ _ => 1) L ψ) (h1 : ψ 1 1 = 1)

local notation "T" => TwistedGroupAlgebra hψ h1
local notation "B" => basis hψ h1
local notation "FunG" => Mon.X (functionAlgebra k G)

local notation "R" => regular hψ h1

/-- A nonzero homogeneous map between regular carriers is a nonzero scalar
multiple of exactly the right multiplication of that degree. -/
theorem regular_homogeneous (g : G) (f : (R).A ⟶ (R).A)
    (hf : ModuleFrame.proj (R) g ≫ f = (FunG) ⊴ₗ f ≫ (R).a) (nf : f ≠ 0) :
    ∃ (i : L) (a : kˣ), i.val = g ∧ f = (a : k) • regularBasis hψ h1 i := by
  classical
  let z : T := f.hom.hom (1 : T)
  have nz : z ≠ 0 := fun hz => nf ((regularRightEquiv hψ h1).symm.injective
    (hz.trans (map_zero (regularRightEquiv hψ h1).symm).symm))
  have someCoord : ∃ i : L, (B).repr z i ≠ 0 := by
    by_contra! h
    apply nz
    apply (B).repr.injective
    rw [(B).repr.map_zero]
    exact Finsupp.ext h
  obtain ⟨i, hi⟩ := someCoord
  let δ : G → k := fun x => if x = i.val then 1 else 0
  have eq := congrArg (fun u => u.hom.hom (δ ⊗ₜ[k] B 1)) hf
  change f.hom.hom (regularWeight hψ h1 (rightRegular g δ) (B 1)) =
    regularWeight hψ h1 δ (f.hom.hom (B 1)) at eq
  rw [regularWeight_basis, OneMemClass.coe_one, rightRegular_apply, one_mul, basis_one,
    map_smul, regularWeight_delta] at eq
  change δ g • z = (B).repr z i • B i at eq
  have gi : g = i.val := by
    by_contra ne
    have dz : δ g = 0 := ite_eq_right ne
    rw [dz, zero_smul] at eq
    exact (smul_ne_zero hi ((B).ne_zero i)) eq.symm
  refine ⟨i, Units.mk0 _ hi, gi.symm, ?_⟩
  have dg : δ g = 1 := ite_eq_left gi
  rw [dg, one_smul] at eq
  apply (regularRightEquiv hψ h1).symm.injective
  rw [map_smul, regularBasis, Module.Basis.map_apply, LinearEquiv.symm_apply_apply]
  exact eq

/-- The nonzero degrees of the regular object are exactly the given subgroup. -/
theorem regular_degree_support (g : G) :
    letI := abelian hψ h1
    letI := linearModuleCategory hψ h1
    (∃ f ∈ ModuleFrame.degree (R) g, f ≠ 0) ↔ g ∈ L := by
  let := abelian hψ h1
  let := linearModuleCategory hψ h1
  constructor
  · rintro ⟨f, hf, nf⟩
    obtain ⟨i, _, rfl, _⟩ := regular_homogeneous hψ h1 g f hf nf
    exact i.property
  · intro hg
    let i : L := ⟨g, hg⟩
    exact ⟨_, regularBasis_mem hψ h1 i, (regularBasis hψ h1).ne_zero i⟩

end CatLib.ProjectiveRep
