/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 01:58:40 +08:00
-/
module

public import CatLib.FusionCategory.SubcategoryEquivalence
public import CatLib.TensorCategory.BraidedAutoequivalence

/-! # The action of braided autoequivalences on fusion subcategories -/

@[expose] public section
noncomputable section
namespace CatLib.BraidedAutEquivClass
open CategoryTheory ClosedSimpleClasses
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
  [FusionCategory k C] [BraidedCategory C]
local notation "A" => BraidedAutEquivClass k C
local notation "Sub" => ClosedSimpleClasses k C

omit [BraidedCategory C] in
theorem eq_of_properties {S T : ClosedSimpleClasses k C}
    (w : ∀ X : C, S.property X ↔ T.property X) : S = T := by
  apply SetLike.ext
  intro i
  exact (S.simple_rep i).symm.trans ((w i.rep).trans (T.simple_rep i))

def pullback (a : BraidedAutEquivClass k C) : Sub ≃o Sub :=
  Quotient.lift (fun F : LinearBraidedEquivalence k C C => comapEquivalence k F.equiv) (by
    rintro F G ⟨e,_⟩
    apply OrderIso.ext
    funext S
    apply eq_of_properties
    intro X
    rw [comapEquivalence_property,comapEquivalence_property]
    exact ⟨S.property.prop_of_iso (e.app X), S.property.prop_of_iso (e.app X).symm⟩) a

theorem pullback_of (F : LinearBraidedEquivalence k C C) (S : Sub) (X : C) :
    (pullback (of F) S).property X ↔ S.property (F.equiv.functor.obj X) :=
  comapEquivalence_property k F.equiv S X

theorem pullback_mul (a b : A) :
    pullback (a*b) = (pullback a).trans (pullback b) := by
  refine Quotient.inductionOn₂ a b fun F G => ?_
  apply OrderIso.ext
  funext S
  change pullback (of (G.trans F)) S = pullback (of G) (pullback (of F) S)
  apply eq_of_properties
  intro X
  rw [pullback_of,pullback_of,pullback_of]
  rfl

instance : MulAction (BraidedAutEquivClass k C) (ClosedSimpleClasses k C) where
  smul a S := (pullback a).symm S
  one_smul S := by
    change (pullback (1:A)).symm S = S
    apply (pullback (1:A)).injective
    rw [OrderIso.apply_symm_apply]
    exact eq_of_properties fun X => (pullback_of LinearBraidedEquivalence.refl S X).symm
  mul_smul a b S := by
    change (pullback (a*b)).symm S = (pullback a).symm ((pullback b).symm S)
    rw [pullback_mul]
    rfl

theorem smul_eq_iff (F : LinearBraidedEquivalence k C C) (S T : Sub) :
    of F • S = T ↔ ∀ X, S.property X ↔ T.property (F.equiv.functor.obj X) := by
  change (pullback (of F)).symm S = T ↔ _
  rw [OrderIso.symm_apply_eq]
  exact ⟨fun e X => by rw [e,pullback_of],
    fun w => eq_of_properties fun X => (w X).trans (pullback_of F T X).symm⟩

theorem smul_eq_iff_simple (F : LinearBraidedEquivalence k C C) (S T : Sub) :
    of F • S = T ↔ ∀ (X : C) [Simple X], S.property X ↔ T.property (F.equiv.functor.obj X) := by
  constructor
  · exact fun e X _ => (smul_eq_iff F S T).mp e X
  · intro w
    change (pullback (of F)).symm S = T
    rw [OrderIso.symm_apply_eq]
    apply SetLike.ext
    intro i
    change S.mem i ↔ (pullback (of F) T).mem i
    rw [← S.simple_rep,← simple_rep,pullback_of]
    exact w i.rep

end CatLib.BraidedAutEquivClass
