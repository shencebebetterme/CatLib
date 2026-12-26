/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.Lemmas.DrinfeldCenter.Factorization
public import Canon.Lemmas.DrinfeldCenter.FusionPivotal
public import Canon.Lemmas.Grothendieck.SimpleClassBasis
public import Canon.Lemmas.TensorCat.CentralizerModular
public import Canon.Lemmas.TensorCat.DeligneGaussSum
public import Canon.Lemmas.TensorCat.FPdimValues
public import Canon.Lemmas.TensorCat.GlobalDimSpherical
public import Canon.Lemmas.TensorCat.SplittingFamily
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.FieldTheory.Extension
public import Mathlib.FieldTheory.KummerPolynomial
public import Mathlib.FieldTheory.Normal.Basic
public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Multilinear.Basic
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.Logic.Small.Basic
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Order.Defs.LinearOrder
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

@[expose] public section
/-! # The central charge of the centralizer of a modular subcategory of a Drinfeld centre -/

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe w v v₁ u u₁

namespace TensorCat

open CategoryTheory MonoidalCategory CategoryTheory.Limits

/-! ### Modular subcategories: fusion, Müger centre, positivity, central charge -/

/-! ### The essential image of a braided full embedding -/

/-! ### Positive twists and braided full embeddings -/

/-! ### The Drinfeld centre of a positive spherical fusion category -/

/-! ### Centralizers in a Drinfeld centre -/

section HalfBraiding

variable {F : Type u} [Category.{v} F] [MonoidalCategory F]

namespace DrinfeldCenter

/-- Two objects `Y` and `W` of a Drinfeld centre centralize each other if and only if the
half-braiding of `Y` at the underlying object of `W` is the inverse of the half-braiding of `W`
at the underlying object of `Y`. -/
theorem centralize_iff_halfBraiding (Y W : DrinfeldCenter F) :
    Centralize Y W ↔
      (halfBraiding Y ((forget F).obj W)).hom = (halfBraiding W ((forget F).obj Y)).inv := by
  have key : (forget F).map ((β_ Y W).hom ≫ (β_ W Y).hom) =
      (halfBraiding Y ((forget F).obj W)).hom ≫ (halfBraiding W ((forget F).obj Y)).hom := rfl
  unfold Centralize
  constructor
  · intro h
    rw [h] at key
    exact (Iso.comp_hom_eq_id _).mp key.symm
  · intro h
    apply hom_ext
    rw [key]
    exact (Iso.comp_hom_eq_id _).mpr h

/-- An object `Y` of a Drinfeld centre centralizes the essential image of a functor `α` to the
centre if and only if, for every object `X` of the source, the half-braiding of `Y` at the
underlying object of `α X` is the inverse of the half-braiding of `α X` at the underlying
object of `Y`. -/
theorem centralizer_essImage_iff {A : Type u₁} [Category.{v₁} A] (α : A ⥤ DrinfeldCenter F)
    (Y : DrinfeldCenter F) :
    centralizer α.essImage Y ↔ ∀ X : A,
      (halfBraiding Y ((forget F).obj (α.obj X))).hom =
        (halfBraiding (α.obj X) ((forget F).obj Y)).inv := by
  constructor
  · intro h X
    exact (centralize_iff_halfBraiding Y (α.obj X)).mp (h _ (α.obj_mem_essImage X))
  · intro h W hW
    exact Centralize.of_iso_right hW.getIso ((centralize_iff_halfBraiding Y _).mpr (h _))

end DrinfeldCenter

end HalfBraiding

/-! ### The centralizer of a modular subcategory of a Drinfeld centre -/

end TensorCat
