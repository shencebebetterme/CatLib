/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Center.Factorization
public import CatLib.TensorCategory.Center.FusionPivotal
public import CatLib.TensorCategory.Grothendieck.SimpleClassBasis
public import CatLib.TensorCategory.CentralizerModular
public import CatLib.TensorCategory.DeligneGaussSum
public import CatLib.TensorCategory.FPdimValues
public import CatLib.TensorCategory.GlobalDimSpherical
public import CatLib.TensorCategory.SplittingFamily.Laws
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
attribute [local instance] CatLib.FusionCenter.centerRigid
/-! # The central charge of the centralizer of a modular subcategory of a Drinfeld centre -/


universe w v v₁ u u₁

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory CategoryTheory.Limits

/-! ### Modular subcategories: fusion, Müger centre, positivity, central charge -/

/-! ### The essential image of a braided full embedding -/

/-! ### Positive twists and braided full embeddings -/

/-! ### The Drinfeld centre of a positive spherical fusion category -/

/-! ### Centralizers in a Drinfeld centre -/

section HalfBraiding

variable {F : Type u} [Category.{v} F] [MonoidalCategory F]

namespace Center
open CategoryTheory.Center

/-- Two objects `Y` and `W` of a Drinfeld centre centralize each other if and only if the
half-braiding of `Y` at the underlying object of `W` is the inverse of the half-braiding of `W`
at the underlying object of `Y`. -/
theorem centralize_iff_halfBraiding (Y W : Center F) :
    Centralizes Y W ↔
      (Y.2.β ((Center.forget F).obj W)).hom = (W.2.β ((Center.forget F).obj Y)).inv := by
  have key : (Center.forget F).map ((β_ Y W).hom ≫ (β_ W Y).hom) =
      (Y.2.β ((Center.forget F).obj W)).hom ≫ (W.2.β ((Center.forget F).obj Y)).hom := rfl
  simp only [Centralizes, doubleBraiding, Iso.trans_hom]
  constructor
  · intro h
    rw [h] at key
    exact (Iso.comp_hom_eq_id _).mp key.symm
  · intro h
    apply (Center.forget _).map_injective
    rw [key]
    exact (Iso.comp_hom_eq_id _).mpr h

/-- An object `Y` of a Drinfeld centre centralizes the essential image of a functor `α` to the
centre if and only if, for every object `X` of the source, the half-braiding of `Y` at the
underlying object of `α X` is the inverse of the half-braiding of `α X` at the underlying
object of `Y`. -/
theorem centralizer_essImage_iff {A : Type u₁} [Category.{v₁} A] (α : A ⥤ Center F)
    (Y : Center F) :
    braidedCentralizer α.essImage Y ↔ ∀ X : A,
      (Y.2.β ((Center.forget F).obj (α.obj X))).hom =
        ((α.obj X).2.β ((Center.forget F).obj Y)).inv := by
  constructor
  · intro h X
    exact (centralize_iff_halfBraiding Y (α.obj X)).mp (h _ (α.obj_mem_essImage X))
  · intro h W hW
    exact Centralizes.of_iso_right hW.getIso ((centralize_iff_halfBraiding Y _).mpr (h _))

end Center

end HalfBraiding

/-! ### The centralizer of a modular subcategory of a Drinfeld centre -/

end CatLib.TensorCategory
