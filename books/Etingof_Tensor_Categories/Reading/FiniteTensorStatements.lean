/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.TensorCategory.FiniteTensor
public import CatLib.CategoryTheory.Abelian.CompositionFactors
public import CatLib.TensorCategory.Pivotal.Basic
public import CatLib.TensorCategory.TensorStructure
public import Mathlib.CategoryTheory.Preadditive.Projective.Preserves

/-! # Chapter 6 statements for checking the scope of CatLib results

The predicates record the requested hypotheses independently of the proofs.
The reader cites the library theorems at the corresponding EGNO numbers. -/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped Classical

namespace books.Etingof_Tensor_Categories.FiniteTensorStatements

open CatLib

universe w u v u' v'

variable (k : Type w) [Field k] [IsAlgClosed k]
variable {C : Type u} [Category.{v} C]
variable {D : Type u'} [Category.{v'} D]

/-- Theorem 6.1.16. A surjective quasi-tensor functor `F`
between finite tensor categories sends projectives to projectives. -/
def preservesProjectives [FiniteTensorCategory k C] [FiniteTensorCategory k D] (F : C ⥤ D) [F.Additive] : Prop :=
  Nonempty (QuasiTensorStructure k F) → IsDominant F → F.PreservesProjectiveObjects

/-- Theorem 6.2.1 in projective coordinates. For each destination
simple `j`, maps to `j.rep` read off the coefficient of its cover in a projective object. -/
def regularObjectImage [FiniteTensorCategory k C] [FiniteTensorCategory k D] (F : C ⥤ D) [F.Additive] : Prop := by
  letI : Finite (SimpleClass C) := FiniteAbelianCategory.finite_simples (k := k)
  letI := Fintype.ofFinite (SimpleClass C)
  let P := SimpleProjectiveCovers.choose k C
  exact Nonempty (QuasiTensorStructure k F) → IsDominant F → ∀ j : SimpleClass D,
    ∑ i : SimpleClass C, (P.fpDim k i.rep * Module.finrank k (F.obj (P.obj i) ⟶ j.rep)) =
      (FiniteTensorCategory.globalFPDim k C / FiniteTensorCategory.globalFPDim k D) *
        FiniteTensorCategory.fpDim k j.rep

/-- Lemma 6.2.4. For the right adjoint `I` of a surjective
quasi-tensor functor `F`, the dimension scale is the ratio of category dimensions. -/
def rightAdjointDimension [FiniteTensorCategory k C] [FiniteTensorCategory k D] (F : C ⥤ D) [F.Additive] (I : D ⥤ C) : Prop :=
  Nonempty (QuasiTensorStructure k F) → IsDominant F → Nonempty (F ⊣ I) → ∀ X : D,
    FiniteTensorCategory.fpDim k (I.obj X) =
      (FiniteTensorCategory.globalFPDim k C / FiniteTensorCategory.globalFPDim k D) *
        FiniteTensorCategory.fpDim k X

/-- Proposition 6.3.1. A fully faithful tensor functor from a
finite tensor category preserves simple objects even for a locally finite target. -/
def preservesSimples [FiniteTensorCategory k C] [TensorCategory k D]
    (F : C ⥤ D) [F.Additive] [F.Monoidal] : Prop :=
  IsTensorFunctor k F → F.Full → ∀ X : C, Simple X → Simple (F.obj X)

/-- Proposition 6.3.3. The dimension inequality for an injective
tensor functor `F` is an equality precisely when `F` is an equivalence. -/
def injectiveDimension [FiniteTensorCategory k C] [FiniteTensorCategory k D] (F : C ⥤ D) [F.Additive] [F.Monoidal] : Prop :=
  IsTensorFunctor k F → F.Full →
    FiniteTensorCategory.globalFPDim k C ≤ FiniteTensorCategory.globalFPDim k D ∧
      (FiniteTensorCategory.globalFPDim k C = FiniteTensorCategory.globalFPDim k D ↔ F.IsEquivalence)

/-- Proposition 6.3.4. For a surjective tensor functor `F`, the
source has at least the target's dimension, with equality exactly for equivalences. -/
def surjectiveDimension [FiniteTensorCategory k C] [FiniteTensorCategory k D] (F : C ⥤ D) [F.Additive] [F.Monoidal] : Prop :=
  IsTensorFunctor k F → IsDominant F →
    FiniteTensorCategory.globalFPDim k D ≤ FiniteTensorCategory.globalFPDim k C ∧
      (FiniteTensorCategory.globalFPDim k C = FiniteTensorCategory.globalFPDim k D ↔ F.IsEquivalence)

/-- Theorem 6.6.1. Over the ground field `k`, the Cartan
determinant vanishes for a nonsemisimple finite tensor category with a
natural isomorphism from the identity to the double dual. -/
def cartanDegenerate [FiniteTensorCategory k C] : Prop := by
  letI : Finite (SimpleClass C) := FiniteAbelianCategory.finite_simples (k := k)
  letI := Fintype.ofFinite (SimpleClass C)
  let P := SimpleProjectiveCovers.choose k C
  exact (¬ ∀ X : C, IsFiniteSemisimple X) → Nonempty (𝟭 C ≅ doubleDual C) →
    ((P.cartan k).map (Nat.castRingHom k)).det = 0

end books.Etingof_Tensor_Categories.FiniteTensorStatements
