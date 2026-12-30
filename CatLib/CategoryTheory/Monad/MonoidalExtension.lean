/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:40:51 +08:00
-/
module

public import CatLib.CategoryTheory.Monad.ExtendAlongFree
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-! # Monoidal comparison on free algebras

The inverse comparison on a free algebra first applies the monad unit
and then the quotient. Monoidality follows from that of the adjunction
unit and the quotient, with no condition on the chosen coequalizers.
-/

@[expose] public section
namespace CatLib.FunctorMonadAction
open CategoryTheory Limits

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    {T : Monad C} [MonoidalCategory T.Algebra] [T.free.LaxMonoidal] [T.forget.LaxMonoidal]
    [T.adj.unit.IsMonoidal] {F : C ⥤ D} [F.LaxMonoidal]
    (s : FunctorMonadAction T F) [HasCoequalizers D] [s.extension.LaxMonoidal]

/-- For a monoidal quotient, the comparison of the extension on free
algebras with the original functor is monoidal. -/
theorem factorIso_monoidal (q : T.forget ⋙ F ⟶ s.extension) [q.IsMonoidal]
    (hq : ∀ M, q.app M = s.quotient M) : s.factorIso.hom.IsMonoidal := by
  have factor : s.factorIso.inv =
      F.leftUnitor.inv ≫ Functor.whiskerRight T.adj.unit F ≫
        (Functor.associator T.free T.forget F).hom ≫ Functor.whiskerLeft T.free q := by
    ext X
    change F.map (T.η.app X) ≫ s.quotient (T.free.obj X) =
      𝟙 _ ≫ F.map (T.adj.unit.app X) ≫ 𝟙 _ ≫ q.app (T.free.obj X)
    rw [Category.id_comp, Category.id_comp, hq,
      show T.adj.unit.app X = T.η.app X from Category.comp_id _]
    rfl
  have : s.factorIso.symm.hom.IsMonoidal := by
    change s.factorIso.inv.IsMonoidal
    rw [factor]
    infer_instance
  exact inferInstanceAs (NatTrans.IsMonoidal s.factorIso.symm.inv)

end CatLib.FunctorMonadAction
