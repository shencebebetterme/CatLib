/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The opposite of an opmonoidal monad.
-/
public import Mathlib.CategoryTheory.Monad.Basic
public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Monoidal.Opposite
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

@[expose] public section
/-!
# Opposite opmonoidal monads

* `CategoryTheory.Monad.mop T`: the opposite bimonad, on the monoidal opposite category.
-/

universe v u

namespace CategoryTheory.Monad

open MonoidalCategory MonoidalOpposite
open Functor.OplaxMonoidal (δ)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  (T : Monad C) [T.toFunctor.OplaxMonoidal]

/-- The monad `T` seen on the monoidal opposite category: the underlying monad of the opposite
bimonad `T^op`.

See more: bruguieres-virelizier-quantum-double-hopf p.10
Convention: the opposite bimonad is this monad together with the opmonoidal structure `mopOplaxMonoidal`; the two halves are separate declarations, as Mathlib carries opmonoidality as an instance. -/
@[simps!]
def mop (T : Monad C) : Monad Cᴹᵒᵖ where
  toFunctor := unmopFunctor C ⋙ T.toFunctor ⋙ mopFunctor C
  η :=
    { app := fun X => (T.η.app X.unmop).mop
      naturality := fun _ _ f => Quiver.Hom.unmop_inj (T.η.naturality f.unmop) }
  μ :=
    { app := fun X => (T.μ.app X.unmop).mop
      naturality := fun _ _ f => Quiver.Hom.unmop_inj (T.μ.naturality f.unmop) }
  assoc X := Quiver.Hom.unmop_inj (T.assoc X.unmop)
  left_unit X := Quiver.Hom.unmop_inj (T.left_unit X.unmop)
  right_unit X := Quiver.Hom.unmop_inj (T.right_unit X.unmop)

/-- The opmonoidal structure of the opposite bimonad: `T₂` with the two arguments exchanged

See more: bruguieres-virelizier-quantum-double-hopf p.10 -/
instance mopOplaxMonoidal : T.mop.toFunctor.OplaxMonoidal where
  η := (Functor.OplaxMonoidal.η T.toFunctor).mop
  δ X Y := (δ T.toFunctor Y.unmop X.unmop).mop
  δ_natural_left f X' := Quiver.Hom.unmop_inj
    (Functor.OplaxMonoidal.δ_natural_right T.toFunctor X'.unmop f.unmop)
  δ_natural_right X' f := Quiver.Hom.unmop_inj
    (Functor.OplaxMonoidal.δ_natural_left T.toFunctor f.unmop X'.unmop)
  oplax_associativity X Y Z := Quiver.Hom.unmop_inj (by
    simp only [unmop_comp]
    exact Functor.OplaxMonoidal.associativity_inv T.toFunctor Z.unmop Y.unmop X.unmop)
  oplax_left_unitality X :=
    Quiver.Hom.unmop_inj (Functor.OplaxMonoidal.right_unitality T.toFunctor X.unmop)
  oplax_right_unitality X :=
    Quiver.Hom.unmop_inj (Functor.OplaxMonoidal.left_unitality T.toFunctor X.unmop)

end CategoryTheory.Monad
