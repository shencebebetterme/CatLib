/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.TensorCategory.Pivotal.SimpleDimension
public import CatLib.FusionCategory.Center.Linear
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.CategoryTheory.Idempotents.Basic

/-! # Integrality of the pivotal trace of a split projector

Pivotal dimensions are eigenvalues of integral fusion matrices. The trace
of any idempotent equals the dimension of its image, so it too is integral.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
open CatLib
open scoped Matrix
namespace CatLib.FusionCenter
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory k C]
  (p : PivotalStructure C)

/-- The pivotal dimension of every object is integral over the integers. -/
theorem pivotalDimension_isIntegral (X : C) : IsIntegral ℤ (pivotalDimension k p X) := by
  classical
  let : Finite (SimpleClass C) := FiniteAbelianCategory.finite_simples (k := k)
  let := Fintype.ofFinite (SimpleClass C)
  let M : Matrix (SimpleClass C) (SimpleClass C) ℤ :=
    Matrix.of fun i j => (fusionMultiplicity k X i.rep j.rep : ℤ)
  let A := M.map (Int.castRingHom k)
  let d (i : SimpleClass C) := pivotalDimension k p i.rep
  let u := fusionUnitClass (C := C) k
  have hd : d ≠ 0 := fun hz =>
    simple_quantumDimension_ne_zero (X := u.rep) k (p.iso.app u.rep) (congrFun hz u)
  have eigen : A.mulVec d = pivotalDimension k p X • d := by
    funext i
    have h := (pivotalDimension_sum_simples k p (X ⊗ i.rep)).symm.trans (pivotalDimension_tensor k p X i.rep)
    simpa [A, M, Matrix.mulVec, dotProduct, d, fusionMultiplicity] using h
  have he := Module.End.hasEigenvalue_of_hasEigenvector
    (show Module.End.HasEigenvector A.mulVecLin (pivotalDimension k p X) d from ⟨Module.End.mem_eigenspace_iff.mpr eigen, hd⟩)
  have root := (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mp he
  rw [Matrix.charpoly_mulVecLin] at root
  refine ⟨M.charpoly, M.charpoly_monic, ?_⟩
  change M.charpoly.eval₂ (Int.castRingHom k) (pivotalDimension k p X) = 0
  rw [Polynomial.eval₂_eq_eval_map, ← M.charpoly_map]
  exact root

omit [IsAlgClosed k] in
/-- The pivotal trace of an idempotent is the pivotal dimension of its image. -/
theorem pivotalTrace_idempotent_eq_dimension {X : C} (t : X ⟶ X) (ht : t ≫ t = t) :
    ∃ Y : C, quantumDimension k (t ≫ p.iso.hom.app X) = pivotalDimension k p Y := by
  obtain ⟨Y, i, e, hi, he⟩ := IsIdempotentComplete.idempotents_split X t ht
  have eh : leftQuantumTrace (t ≫ p.iso.hom.app X) = p.dim Y := by
    rw [← he, Category.assoc, leftQuantumTrace_cyclic]
    change leftQuantumTrace ((i ≫ p.iso.hom.app X) ≫ (doubleDual C).map e) = _
    have hn : e ≫ p.iso.hom.app Y = p.iso.hom.app X ≫ (doubleDual C).map e := p.iso.hom.naturality e
    rw [Category.assoc, ← hn, ← Category.assoc, hi, Category.id_comp]
    rfl
  exact ⟨Y, congrArg (TensorCategory.unitEndEquiv (k := k) (C := C)).symm eh⟩

/-- The pivotal trace of an idempotent is an algebraic integer. -/
theorem pivotalTrace_idempotent_isIntegral {X : C} (t : X ⟶ X) (ht : t ≫ t = t) :
    IsIntegral ℤ (quantumDimension k (t ≫ p.iso.hom.app X)) := by
  obtain ⟨Y, eq⟩ := pivotalTrace_idempotent_eq_dimension k p t ht
  rw [eq]
  exact pivotalDimension_isIntegral k p Y

/-- Pivotal trace of an endomorphism after forgetting its central structure. -/
def underlyingPivotalTrace (Z : Center C) : (Z ⟶ Z) →ₗ[k] k :=
  ((quantumDimensionLinear k Z.1).comp (Linear.rightComp k Z.1 (p.iso.hom.app Z.1))).comp
    ((Center.forget C).mapLinearMap k)

end CatLib.FusionCenter
