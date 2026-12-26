/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 14:41:45 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.DiagonalRepresentation
public import CatLib.FusionCategory.Dimension.IntrinsicCodegree
public import CatLib.FusionRing.Codegree.Corner

/-! # Formal codegrees of multifusion categories

The formal codegree on each nonzero diagonal restriction is the original
formal codegree. For a complex multifusion category this reduces Ostrik's
Theorem 1.2 to the fusion case. Neither indecomposability nor sphericality
is required.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory GrothendieckRing InducedUnit BlockMorita
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
attribute [local instance] Abelian.hasFiniteBiproducts blockFusion
variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [MultifusionCategory k C] [Fintype (SimpleClass C)]
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]

/-- The based ring with the original Grothendieck ring as underlying ring. -/
abbrev GrothendieckRing.multifusionBasis (C : Type*) [Category* C] [MultifusionCategory k C] :=
  semisimpleBasedRingData k (IsMultifusionCategory.semisimple k (C := C))

omit [Fintype (SimpleClass C)] in
theorem GrothendieckRing.multifusionBasis_apply (i : SimpleClass C) :
    (multifusionBasis k C).basis i = of i.rep :=
  compositionBasis_apply k _

omit [Fintype (SimpleClass C)] in
theorem GrothendieckRing.multifusionBasis_dual (i : SimpleClass C) :
    (multifusionBasis k C).dual i = fusionDualClass k i :=
  letI := AdmitsMultifusion.ofExisting k C
  SimpleClass.dual_eq_fusionDualClass k i

/-- The scalar of the Schur element is unchanged by restriction to any
simple unit summand whose projector is nonzero. -/
theorem BlockMorita.diagonalRepresentation_codegree {U : C} [Simple U] (u : Retract U (𝟙_ C))
    [Fintype (SimpleClass (Block u u))]
    (ρ : GrothendieckRing C →+* Module.End ℂ V) (irr : IsIrreducibleFusionRepresentation ρ)
    (ne : ρ (of U) ≠ 0) :
    Codegree.formal (multifusionBasis k (Block u u)) (diagonalRepresentation k u ρ) =
      Codegree.formal (multifusionBasis k C) ρ := by
  refine Codegree.formal_corner _ ρ ?_ _ (projector_idempotent k u ρ) ne _
    (diagonalRepresentation k u ρ) (diagonalLabels k u) ?_ ?_ ?_ ?_
  · simp only [multifusionBasis_apply]
    exact irr
  · intro j
    rw [multifusionBasis_dual, multifusionBasis_dual, diagonalLabels_dual]
  · intro j
    rw [multifusionBasis_apply, multifusionBasis_apply, diagonalRepresentation_simple]
  · intro j
    rw [multifusionBasis_apply, diagonalLabel_of]
    exact projector_right_support k u ρ _
  · intro i hi
    rw [multifusionBasis_apply]
    exact compress_off_diagonal k u ρ i hi

section Complex
variable {D : Type*} [Category* D] [MultifusionCategory ℂ D] [Fintype (SimpleClass D)]
    (ρ : GrothendieckRing D →+* Module.End ℂ V)

omit [Nontrivial V] [FiniteDimensional ℂ V] in
theorem InducedUnit.formal_eq_representationCodegree :
    Codegree.formal (multifusionBasis ℂ D) ρ = representationCodegree ρ := by
  simp only [Codegree.formal, multifusionBasis_apply, multifusionBasis_dual, representationCodegree]

/-- Ostrik, Theorem 1.2 for complex multifusion categories, including
a decomposable tensor unit and arbitrary finite-dimensional simples. -/
theorem InducedUnit.multifusionCodegree_isDNumber (irr : IsIrreducibleFusionRepresentation ρ) :
    IsDNumber (representationCodegree ρ) := by
  obtain ⟨X,s,u,h⟩ := exists_nonzero_unit_summand ℂ ρ
  let : FusionCategory ℂ (Block u u) := blockFusion ℂ u
  let := SimpleClass.fintype ℂ (Block u u)
  let := CornerRepresentation.nontrivial_range (ρ (of X)) h
  rw [← formal_eq_representationCodegree, ← diagonalRepresentation_codegree ℂ u ρ irr h,
    formal_eq_representationCodegree]
  exact representationCodegree_isDNumber _ (diagonalRepresentation_irreducible ℂ u ρ irr)

end Complex
end CatLib
