/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:47:00 +08:00
-/
module

public import CatLib.CategoryTheory.MonoidalDual

/-! # Comparing monoidal quotients

A pointwise factorization of one monoidal transformation through a second
assembles into a monoidal transformation if the second is pointwise epic
and remains so under tensor products. On a right rigid source this compares
strong monoidal quotients by a canonical isomorphism.
-/

@[expose] public section
noncomputable section
namespace CatLib.MonoidalQuotient
open CategoryTheory MonoidalCategory Functor.LaxMonoidal

variable {C D : Type*} [Category* C] [Category* D] {H F G : C ⥤ D}
    (p : H ⟶ F) (q : H ⟶ G) [∀ X, Epi (p.app X)]
    (h : ∀ X, ∃ f, p.app X ≫ f = q.app X)

/-- Pointwise descent through an epimorphic natural transformation. -/
def factor : F ⟶ G where
  app X := (h X).choose
  naturality X Y f := by
    rw [← cancel_epi (p.app X),← p.naturality_assoc, (h Y).choose_spec,
      ← Category.assoc,(h X).choose_spec,q.naturality]

@[reassoc (attr := simp)] theorem factor_app (X : C) :
    p.app X ≫ (factor p q h).app X = q.app X := (h X).choose_spec

variable [MonoidalCategory C] [MonoidalCategory D]
    [H.LaxMonoidal] [F.Monoidal] [G.Monoidal] [p.IsMonoidal] [q.IsMonoidal]
    [∀ X Y, Epi (p.app X ⊗ₘ p.app Y)]

instance factor_monoidal : (factor p q h).IsMonoidal where
  unit := by
    rw [← NatTrans.IsMonoidal.unit (τ := p), Category.assoc, factor_app,
      NatTrans.IsMonoidal.unit]
  tensor X Y := by
    rw [← cancel_epi (p.app X ⊗ₘ p.app Y), ← NatTrans.IsMonoidal.tensor_assoc,
      factor_app, tensorHom_comp_tensorHom_assoc, factor_app, factor_app,
      NatTrans.IsMonoidal.tensor]

variable [RightRigidCategory C]

/-- The monoidal factor is automatically invertible by rigidity. -/
def comparison : F ≅ G := by
  letI := NatTrans.IsMonoidal.isIso_of_rightRigid (factor p q h)
  exact asIso (factor p q h)

instance comparison_monoidal : (comparison p q h).hom.IsMonoidal :=
  factor_monoidal p q h

@[reassoc (attr := simp)] theorem comparison_hom_app (X : C) :
    p.app X ≫ (comparison p q h).hom.app X = q.app X := factor_app p q h X

end CatLib.MonoidalQuotient
