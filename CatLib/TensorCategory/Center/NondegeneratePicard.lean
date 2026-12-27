/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 12:36:02 +08:00
-/
module

public import CatLib.TensorCategory.Center.FiniteMugerCriterion
public import CatLib.TensorCategory.Center.PositiveActionOnClasses

/-! # The Picard group of a nondegenerate braided tensor category

The positive Picard boundary is an isomorphism when the Müger center
is trivial. The finite tensor version of the factorization criterion
works in arbitrary characteristic and includes braided fusion categories.
A Deligne product is needed only to prove bijectivity. The forward map
is the same restriction of center transport for every product model.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardClasses
open CategoryTheory FusionCenter BraidedAutEquivClass
attribute [local instance] Abelian.hasFiniteBiproducts

universe u
variable (k : Type u) [Field k] [IsAlgClosed k] (C : Type (u+1)) [Category.{u} C]
    [FiniteTensorCategory k C] [BraidedCategory C] (nd : IsMugerNondegenerate C)

include nd in
/-- The positive boundary is bijective by Davydov–Nikshych, Corollary 4.6,
and the Müger criterion for factorizability. -/
theorem positiveBoundary_bijective_of_nondegenerate :
    Function.Bijective (positiveBoundary k C) := by
  obtain ⟨P, _, _, T, _⟩ := exists_finiteTensorDeligne k C C
  exact (positiveBoundaryIso k C ((isFactorizable_iff_muger_finite k C T).mpr nd)).bijective

/-- The canonical group isomorphism from module classes to braided
autoequivalence classes, with no Deligne product among the inputs. -/
def nondegenerateBoundaryIso (nd : IsMugerNondegenerate C) :
    PicardClasses k C ≃* BraidedAutEquivClass k C :=
  MulEquiv.ofBijective (positiveBoundary k C) (positiveBoundary_bijective_of_nondegenerate k C nd)

@[simp] theorem nondegenerateBoundaryIso_apply (x : PicardClasses k C) :
    nondegenerateBoundaryIso k C nd x = positiveBoundary k C x := rfl

/-- On a module representative, restrict right-to-left center transport
to the negative braided section. -/
theorem nondegenerateBoundaryIso_mk (M : PicardModule k C) :
    nondegenerateBoundaryIso k C nd (Quotient.mk _ M) =
      restrictionHom k C M.positiveSymmetry := rfl

/-- The image of a module can be identified by a monoidal comparison
along the negative section, without opening a quotient or choosing an inverse. -/
theorem nondegenerateBoundaryIso_mk_eq_iff (M : PicardModule k C) (g : BraidedAutEquivClass k C) :
    nondegenerateBoundaryIso k C nd (Quotient.mk _ M) = g ↔
      Restricts (reverseBraided (A := C)) M.positiveSymmetry.val g :=
  restriction_eq_iff M.positiveSymmetry g

/-- Under the isomorphism the natural action of braided autoequivalences
on the Picard group is conjugation. -/
theorem nondegenerateBoundaryIso_action (g : BraidedAutEquivClass k C) (x : PicardClasses k C) :
    nondegenerateBoundaryIso k C nd (positiveAction k C g x) =
      g * nondegenerateBoundaryIso k C nd x * g⁻¹ :=
  positive_equivariant k C g x

end CatLib.PicardClasses
