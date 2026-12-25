/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 08:26:34 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Monad
public import CatLib.CategoryTheory.Monoidal.Bimonad.Cross.Strict
public import CatLib.CategoryTheory.Monoidal.StrictFunctor
import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Pair.Strict
import CatLib.CategoryTheory.Monoidal.RelativeCenterRetract

/-! # Strict comparison for the centralizer of a functor

GHS Proposition 3.10. A crossing transports along an isomorphism of
underlying objects, and a central morphism over an identity determines
the crossing uniquely. Thus the monadic comparison is an isomorphism
over the target with strict tensor and unit constraints in both directions.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category MonoidalCategory Bimonad
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  (F : C ⥤ D) [F.Monoidal]

namespace RelativeCenter

theorem forget_separated : Cross.Separated (forget F) := by
  rintro ⟨X, p⟩ ⟨Y, q⟩ f e h
  change X = Y at e
  subst Y
  change f.f = 𝟙 X at h
  have g : p.β = q.β := by
    funext A
    apply Iso.ext
    have d : f.f ▷ F.obj A ≫ (q.β A).hom = (p.β A).hom ≫ F.obj A ◁ f.f := f.comm A
    simpa [h] using d.symm
  cases p
  cases q
  congr

theorem forget_reindex : Cross.Reindex (forget F) := by
  intro M X i
  refine ⟨retractObj (𝟙 M) i.inv i.hom i.inv_hom_id i.hom_inv_id, rfl,
    retractProj (𝟙 M) i.inv i.hom i.inv_hom_id i.hom_inv_id, comp_id _⟩

end RelativeCenter

namespace HopfDouble.Relative
open MonadAlgebras
variable {F} [RigidCategory C] [RigidCategory D] (p : Relative F)
local notation "K" => Monad.comparison (adjunction p)

instance centralComparison_isIso : (K).IsIso :=
  Cross.strict p.adjunction (RelativeCenter.forget_separated F) (RelativeCenter.forget_reindex F)

/-- The underlying functor is the comparison, with action the counit. -/
def centralIso : IsoCat (RelativeCenter F) p.monad.Algebra := (K).asIsomorphism

theorem centralIso_over : (centralIso p).functor ⋙ p.monad.forget = RelativeCenter.forget F :=
  rfl

theorem centralIso_inverse_over :
    (centralIso p).inverse ⋙ RelativeCenter.forget F = p.monad.forget := by
  rw [← centralIso_over p, ← Functor.assoc, IsoCat.counit_eq, Functor.id_comp]

instance centralIsoMonoidal : (centralIso p).toEquivalence.functor.Monoidal :=
  inferInstanceAs (K).Monoidal

theorem centralIso_strict : StrictMonoidal (centralIso p).toEquivalence.functor where
  unit := identity_of_separated (Cross.separated p.monad) _ rfl rfl
  tensor _ _ := identity_of_separated (Cross.separated p.monad) _ rfl rfl

theorem centralIso_inverse_strict :
    letI := (centralIso p).toEquivalence.inverseMonoidal
    StrictMonoidal (centralIso p).toEquivalence.inverse :=
  StrictMonoidal.inverse (centralIso p) (centralIso_strict p)

/-- Equation (3.23) characterizes the action already among all maps
from the centralizer. -/
theorem centralIso_action (A : RelativeCenter F) :
    ∃! a : (p A.1).obj ⟶ A.1, ∀ X : C,
      (p A.1).part.app X ≫ F.obj X ◁ a = (A.2.β X).hom := by
  refine ⟨((centralIso p).functor.obj A).a, p.counit_spec A, ?_⟩
  intro a ha
  apply (p A.1).hom_ext
  exact fun X => (ha X).trans (p.counit_spec A X).symm

/-- Equation (3.24) determines the unique crossing on the given carrier,
including its inverse. Here the universal family is in mate coordinates. -/
theorem centralIso_crossing (M : p.monad.Algebra) :
    ∃! b : RelativeHalfBraiding F M.A, ∀ X : C,
      (b.β X).hom = (p M.A).part.app X ≫ F.obj X ◁ M.a := by
  obtain ⟨A, rfl⟩ := (centralIso p).objEquiv.surjective M
  refine ⟨A.2, fun X => (p.counit_spec A X).symm, ?_⟩
  intro b hb
  have e : b.β = A.2.β := by
    funext X
    exact Iso.ext ((hb X).trans (p.counit_spec A X))
  cases A with
  | mk Y d =>
    change b.β = d.β at e
    cases b
    cases d
    congr

end HopfDouble.Relative
end CatLib
