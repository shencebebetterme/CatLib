/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.TensorCategory.Laws
public import CatLib.FusionRing.PositiveBasis
public import CatLib.CategoryTheory.Monoidal.Grothendieck

/-! # Classes of objects, tensor products and fusion matrices -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped Classical

namespace CatLib

universe w v u

/-- EGNO 1.5.8. An integral virtual combination of simple isomorphism classes of `C`.
Finite support permits infinitely many different simple objects in the category. -/
abbrev GrothendieckGroup (C : Type u) [Category.{v} C] [HasZeroMorphisms C] :=
  SimpleClass C →₀ ℤ

variable {C : Type u} [Category.{v} C]

section Classes
variable [HasZeroMorphisms C]

/-- The class contributed by the factors of a composition series `s`, with multiplicities. -/
def ObjectCompositionSeries.toGrothendieckGroup {X : C} (s : ObjectCompositionSeries X) :
    GrothendieckGroup C := (s.factors.map (fun i => Finsupp.single i (1 : ℤ))).sum

/-- A simple last quotient contributes one copy of its class. -/
@[simp] theorem ObjectCompositionSeries.class_snoc (S : ShortComplex C) (h : S.ShortExact)
    (hX : Simple S.X₃) (s : ObjectCompositionSeries S.X₁) :
    (s.snoc S h hX).toGrothendieckGroup =
      Finsupp.single (@SimpleClass.of _ _ _ S.X₃ hX) 1 + s.toGrothendieckGroup := by
  simp [toGrothendieckGroup, factors]

end Classes

section Multiplicity
variable [Preadditive C] [MonoidalCategory C]
variable (k : Type w) [Field k] [Linear k C]

/-- In a split semisimple category this is the multiplicity of `Z` in `X ⊗ Y` for simple
`Z` (4.9). The Hom-space formula also makes sense before imposing those hypotheses. -/
def fusionMultiplicity (X Y Z : C) : ℕ := Module.finrank k (Z ⟶ X ⊗ Y)

/-- The multiplicities are independent of the three representatives. -/
theorem fusionMultiplicity_congr {X X' Y Y' Z Z' : C}
    (a : X ≅ X') (b : Y ≅ Y') (c : Z ≅ Z') :
    fusionMultiplicity k X Y Z = fusionMultiplicity k X' Y' Z' :=
  (Linear.homCongr k c (a ⊗ᵢ b)).finrank_eq

end Multiplicity

variable [Abelian C] [MonoidalCategory C] (k : Type w) [Field k] [Linear k C]
variable [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory k C]

/-- The fusion matrix of `X` has input simple `j` in column `j` and output simple `i`
in row `i`. The entry is the dimension of `Hom(i, X ⊗ j)`. In a split semisimple category
this counts the multiplicity of the simple `i` in `X ⊗ j`. -/
def fusionMatrix (X : C) : Matrix (SimpleClass C) (SimpleClass C) ℕ :=
  fun i j => fusionMultiplicity k X j.rep i.rep

/-- For an actual object `X` in a fusion category, its FP dimension is the spectral radius
of its complexified fusion matrix (§§3.3 and 4.5). -/
def fusionFPDim [IsAlgClosed k] (X : C) : ℝ := by
  letI : Finite (SimpleClass C) := FiniteAbelianCategory.finite_simples (k := k)
  letI := Fintype.ofFinite (SimpleClass C)
  exact (spectralRadius ℂ ((fusionMatrix k X).map (Nat.castRingHom ℂ))).toReal

variable [IsAlgClosed k]

/-- Total FP dimension of a fusion category, summing the squared simple dimensions (6.1.8). -/
def fusionGlobalFPDim : ℝ := by
  letI : Finite (SimpleClass C) := FiniteAbelianCategory.finite_simples (k := k)
  letI := Fintype.ofFinite (SimpleClass C)
  exact ∑ i : SimpleClass C, fusionFPDim k i.rep ^ 2

/-- Definition 9.6.1. Every object in an integral fusion category has integral FP dimension. -/
def IsIntegralFusion : Prop := ∀ X : C, ∃ n : ℤ, fusionFPDim k X = n

/-- Definition 9.6.1. Weak integrality asks only that the global FP dimension be an integer. -/
def IsWeaklyIntegralFusion : Prop := ∃ n : ℤ, fusionGlobalFPDim (C := C) k = n

/-- Integrality implies weak integrality by summing integer squares over the simple classes. -/
theorem IsIntegralFusion.isWeaklyIntegral (h : IsIntegralFusion (C := C) k) :
    IsWeaklyIntegralFusion (C := C) k := by
  let : Finite (SimpleClass C) := FiniteAbelianCategory.finite_simples (k := k)
  let := Fintype.ofFinite (SimpleClass C)
  choose d hd using h
  refine ⟨∑ i : SimpleClass C, d i.rep ^ 2, ?_⟩
  simp [fusionGlobalFPDim, hd]

end CatLib
