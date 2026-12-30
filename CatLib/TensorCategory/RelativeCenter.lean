/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.FusionCategory.BraidedRestriction
public import CatLib.TensorCategory.Center.Factorization
public import CatLib.TensorCategory.CentralizerFunctor
public import CatLib.Models.GradedVec.Scalar.ToricCenter
public import CatLib.Models.GradedVec.Scalar.SuperLine
public import Mathlib.CategoryTheory.Bicategory.End
public import Mathlib.CategoryTheory.Monoidal.Bimod
public import Mathlib.CategoryTheory.Monoidal.CommMon_
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.CategoryTheory.Monoidal.Transport

@[expose] public section
attribute [local instance] CatLib.FusionCenter.centerRigid
/-! # Centralizers of images in a Drinfeld centre -/

universe w v v₁ v₂ u u₁ u₂

namespace CatLib.TensorCategory

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

section Lift

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] [BraidedCategory A]
  {M : Type u₂} [Category.{v₂} M] [MonoidalCategory M] [BraidedCategory M]

/-- A braided full embedding whose essential image is a monoidal class of objects is a braided
equivalence onto the full subcategory of that class. -/
theorem isBraidedEquivalent_fullSubcategory_of_essImage (k : Type*) [Field k] [Preadditive A]
    [Linear k A] [Preadditive M] [Linear k M] (F : A ⥤ M) [F.Braided] [F.Full] [F.Faithful]
    [F.Additive] [F.Linear k] (P : ObjectProperty M) [P.IsMonoidal] (h : F.essImage = P) :
    IsBraidedEquivalent k A P.FullSubcategory := by
  let j : LinearBraidedEmbedding k A M := { F, ff := Functor.FullyFaithful.ofFullyFaithful F }
  exact (isBraidedEquivalent_iff_nonempty k _ _).mpr
    ⟨j.equivToImage P fun X => (congrFun h X).symm.to_iff⟩

end Lift

end CatLib.TensorCategory
