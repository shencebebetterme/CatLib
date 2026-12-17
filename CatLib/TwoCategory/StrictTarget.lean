/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:07:39 +08:00
-/
module

public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import Mathlib.CategoryTheory.Bicategory.Strict.Basic

/-! # Strictness of the bicategory of pseudofunctors into a strict target

A modification which is pointwise transport by equality witnesses equality
of strong transformations. Apply this to the associator and both unitors.
-/

@[expose] public section
namespace CatLib.TwoCategory
open CategoryTheory Bicategory Pseudofunctor StrongTrans
variable {B C : Type*} [Bicategory B] [Bicategory C]
    {F G : Pseudofunctor B C} {t s : F ⟶ G}
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-- Pointwise transports force the naturality isomorphisms to agree as well. -/
theorem eq_of_transport (m : t ⟶ s)
    (h : ∀ X, ∃ e : t.app X = s.app X, m.as.app X = eqToHom e) : t = s := by
  have a : t.app = s.app := funext fun X => (h X).choose
  cases t with
  | mk t n ht it ct =>
    cases s with
    | mk s p hs is cs =>
      change t = s at a
      subst s
      have b : @n = @p := by
        funext X Y f
        apply Iso.ext
        have q := m.as.naturality f
        rw [(h X).choose_spec, (h Y).choose_spec] at q
        simpa using q.symm
      subst p
      rfl

/-- Evaluation of an equality modification is transport along the component equality. -/
theorem transport_app (e : t = s) (X : B) :
    (eqToHom e).as.app X = eqToHom (congrArg (fun z : F ⟶ G => z.app X) e) := by
  subst e
  rfl

/-- A pointwise equality isomorphism is the corresponding equality isomorphism. -/
theorem iso_eq_transport (m : t ≅ s)
    (h : ∀ X, ∃ e : t.app X = s.app X, m.hom.as.app X = eqToHom e) (e : t = s) :
    m = eqToIso e := by
  apply Iso.ext
  apply StrongTrans.homCategory.ext
  intro X
  exact (h X).choose_spec.trans (transport_app e X).symm

/-- Composition of strong transformations into any strict target is strict.
The source may be a weak bicategory. -/
instance strictPseudofunctors [Bicategory.Strict C] :
    Bicategory.Strict (Pseudofunctor B C) where
  id_comp t := eq_of_transport (λ_ t).hom fun X =>
    ⟨Bicategory.Strict.id_comp (t.app X), by simp [Bicategory.Strict.leftUnitor_eqToIso]⟩
  comp_id t := eq_of_transport (ρ_ t).hom fun X =>
    ⟨Bicategory.Strict.comp_id (t.app X), by simp [Bicategory.Strict.rightUnitor_eqToIso]⟩
  assoc t s r := eq_of_transport (α_ t s r).hom fun X =>
    ⟨Bicategory.Strict.assoc (t.app X) (s.app X) (r.app X), by
      simp [Bicategory.Strict.associator_eqToIso]⟩
  leftUnitor_eqToIso t := iso_eq_transport (λ_ t) (fun X =>
    ⟨Bicategory.Strict.id_comp (t.app X), by simp [Bicategory.Strict.leftUnitor_eqToIso]⟩) _
  rightUnitor_eqToIso t := iso_eq_transport (ρ_ t) (fun X =>
    ⟨Bicategory.Strict.comp_id (t.app X), by simp [Bicategory.Strict.rightUnitor_eqToIso]⟩) _
  associator_eqToIso t s r := iso_eq_transport (α_ t s r) (fun X =>
    ⟨Bicategory.Strict.assoc (t.app X) (s.app X) (r.app X), by
      simp [Bicategory.Strict.associator_eqToIso]⟩) _

end CatLib.TwoCategory
