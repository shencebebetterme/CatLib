/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:04:23 +08:00
-/
import CatLib.TwoCategory.Morita.Evaluation

/-! # Higher Eilenberg–Watts on modifications -/
open CategoryTheory Bicategory Pseudofunctor StrongTrans CatLib CatLib.TwoCategory
open CatLib.TwoCategory.Morita

noncomputable section
section
variable {B D : Type*} [Bicategory B] [Bicategory D]
    {F H : B ⥤ᵖ D} {η θ : F ⟶ H} {G : B}
    (h : ∀ X : B, Nonempty (Condensation G X))

include h in
example (t : η.app G ⟶ θ.app G)
    (w : ∀ a : G ⟶ G, F.map a ◁ t ≫ (θ.naturality a).hom =
      (η.naturality a).hom ≫ t ▷ H.map a) :
    ∃! m : η ⟶ θ, m.as.app G = t :=
  ⟨Morita.extend h t w, extend_app h t w, fun _ e =>
    modification_ext h (e.trans (extend_app h t w).symm)⟩

end

universe w v u
variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    {A : Type u} [Category.{v} A] [MultifusionCategory k A]
    {D : Type*} [Bicategory D] {F H : ModCat.{v,u} k A ⥤ᵖ D} {η θ : F ⟶ H}

example : (η ⟶ θ) ≃ ((Morita.evaluation k A D).map η ⟶ (Morita.evaluation k A D).map θ) :=
  evaluationEquiv k A η θ

example (m : η ⟶ θ) : (evaluationEquiv k A η θ m).as.app (MonoidalSingleObj.star A) =
    m.as.app (ModCat.regular k A) := rfl

example {m n : η ⟶ θ} (e : m.as.app (ModCat.regular k A) = n.as.app (ModCat.regular k A)) :
    m = n := regular_ext k A e

example (e : (Morita.evaluation k A D).map η ≅ (Morita.evaluation k A D).map θ) :
    η ≅ θ := Morita.liftIso k A e

#print axioms Morita.square_comp_iff
#print axioms Morita.recover
#print axioms Morita.cancel_square
#print axioms Morita.atRetract_square
#print axioms Morita.atRetract_eq
#print axioms Morita.modificationEquiv
#print axioms Morita.modification_ext
#print axioms Morita.restrictTrans
#print axioms Morita.restrict
#print axioms Morita.restrictionFullyFaithful
#print axioms Morita.evaluation
#print axioms Morita.evaluationFullyFaithful
#print axioms Morita.evaluationEquiv
#print axioms Morita.regular_ext
#print axioms Morita.liftIso
