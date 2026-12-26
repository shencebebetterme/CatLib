/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.FusionCategory.Grothendieck.Grothendieck
public import CatLib.TensorCategory.Pivotal.Structure
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Squared norms, categorical dimension and pseudo-unitarity -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory
namespace CatLib

universe u v w

section FusionDimension

variable {D : Type u} [Category.{v} D] [Abelian D] [MonoidalCategory D]
variable (k : Type w) [Field k] [Linear k D] [RigidCategory D] [MonoidalPreadditive D]
variable [IsFusionCategory k D]

/-- The product of the two traces in (7.70), viewed in `k` via the scalar endomorphisms
of the tensor unit. For simple `X` it is the squared norm computed with `e`. -/
def squaredNormOfIso {X : D} (e : X ≅ (doubleDual D).obj X) : k :=
  (TensorCategory.unitEndEquiv (k := k) (C := D)).symm (leftQuantumTrace e.hom) *
    (TensorCategory.unitEndEquiv (k := k) (C := D)).symm (leftQuantumTrace (rightAdjointMate e.inv))

/-- Sum of squared norms over all simple classes, using identifications with their double
duals. The independence of these choices is the assertion preceding Definition 7.21.2. -/
def categoricalDimOfIso (e : ∀ i : SimpleClass D, i.rep ≅ (doubleDual D).obj i.rep) : k := by
  letI : Finite (SimpleClass D) := FiniteAbelianCategory.finite_simples (k := k)
  letI := Fintype.ofFinite (SimpleClass D)
  exact ∑ i, squaredNormOfIso k (e i)

variable [Linear ℂ D] [IsFusionCategory ℂ D]

/-- Definition 9.4.4 for a complex fusion category. The identifications exist by 4.8.1
and (7.70) makes the dimension independent of them. -/
def IsPseudoUnitary (D : Type u) [Category.{v} D] [Abelian D] [MonoidalCategory D]
    [Linear ℂ D] [RigidCategory D] [MonoidalPreadditive D] [IsFusionCategory ℂ D] : Prop :=
  ∃ e, categoricalDimOfIso (D := D) ℂ e = (fusionGlobalFPDim (C := D) ℂ : ℂ)

end FusionDimension

end CatLib
