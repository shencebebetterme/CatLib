/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Tannakian and super-Tannakian categories along braided equivalences, and super vector spaces as
the simplest super-Tannakian category.
-/
public import CatLib.FusionCategory.Tannakian.Symmetric
public import CatLib.Models.FiniteGroupRepresentations.TrivialParity

@[expose] public section
/-! # Tannakian and super-Tannakian Müger centres -/

universe w v u

open CategoryTheory MonoidalCategory CatLib.TensorCategory

namespace CatLib.TwoCategory

/-- A braided linear category is the category of representations of a finite supergroup when it is
`Rep(G, u)` for a finite group `G` and a central element `u` with `u ^ 2 = 1`. Here `u = 1` is
allowed, so that Tannakian categories are included. -/
def IsSupergroupRep (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [BraidedCategory C] : Prop :=
  ∃ (G : Type w) (_ : Group G) (_ : Finite G) (u : G) (hu : u ∈ Subgroup.center G), u ^ 2 = 1 ∧
    ∃ (e : C ≌ FDRep k G) (_ : e.functor.Monoidal), e.functor.Linear k ∧ ∀ X Y : C,
      Functor.LaxMonoidal.μ e.functor X Y ≫ e.functor.map (β_ X Y).hom =
        FDRep.superBraiding u hu (e.functor.obj X) (e.functor.obj Y) ≫
          Functor.LaxMonoidal.μ e.functor Y X

variable (k : Type w) [Field k] [NeZero (2 : k)]

/-- For `u = 1` the signed flip is the flip. -/
theorem superBraiding_one {G : Type w} [Group G] (X Y : FDRep k G) :
    FDRep.superBraiding 1 (Subgroup.one_mem _) X Y = (β_ X Y).hom :=
  Tannaka.trivial_crossing k X Y

end CatLib.TwoCategory
