/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:23:02 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.Gauging.Crossed
public import CatLib.TensorCategory.Crossed.Gauging.MarkedEquivalence
public import CatLib.TwoCategory.Biequivalence

/-! # Object equivalences in the gauging bicategories

For both bicategories the original relation on representatives is exactly
existence of a bicategorical equivalence. In particular the two quotients
are effective.
-/

@[expose] public section
noncomputable section
namespace CatLib.Gauging

open CategoryTheory CrossedBraiding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
universe v w u
variable {k G : Type u} [Field k] [IsAlgClosed k] [Group G]

namespace Marked
variable {X Y : Marked.{v,w} k G}

theorem equivalent_iff_equivalence :
    X.Equivalent Y ↔ Nonempty (Bicategory.Equivalence X Y) := by
  rw [equivalent_iff]
  constructor
  · rintro ⟨F,h⟩
    exact ⟨toEquivalence F⟩
  · rintro ⟨e⟩
    let E := CategoryTheory.Equivalence.mk e.hom.toFunctor e.inv.toFunctor
      ((forget X X).mapIso e.unit) ((forget Y Y).mapIso e.counit)
    exact ⟨e.hom, E.isEquivalence_functor⟩

theorem equivalence : Equivalence (Marked.Equivalent.{v,w} (k := k) (G := G)) := by
  refine ⟨fun X => equivalent_iff.mpr ⟨𝟙 X, inferInstanceAs (𝟭 X.carrier).IsEquivalence⟩, ?_, ?_⟩
  · intro X Y h
    exact equivalent_iff_equivalence.mpr
      ((equivalent_iff_equivalence.mp h).map TwoCategory.reverse)
  · intro X Y Z h k
    exact equivalent_iff_equivalence.mpr
      ⟨TwoCategory.chain (equivalent_iff_equivalence.mp h).some (equivalent_iff_equivalence.mp k).some⟩

theorem mk_eq_iff :
    Quot.mk Marked.Equivalent X = Quot.mk Marked.Equivalent Y ↔ X.Equivalent Y := by
  rw [Quot.eq, (equivalence.{v,w} (k := k) (G := G)).eqvGen_iff]

end Marked

namespace Crossed
variable [Finite G] {X Y : Crossed.{v,w} k G}

/-- A crossed equivalence has a monoidal equivariant inverse. -/
def toEquivalence (e : CrossedEquivalence X.crossing Y.crossing) :
    Bicategory.Equivalence X Y := by
  let E := e.equiv.toFunctor.asEquivalence
  let : E.functor.Monoidal := e.monoidal
  let := E.inverseMonoidal
  exact Bicategory.Equivalence.mkOfAdjointifyCounit
    (f := e.toCrossedFunctor) (g := e.symm.toCrossedFunctor)
    (isoMk e.equiv.unitIso (inferInstanceAs E.unit.IsMonoidal))
    (isoMk e.equiv.counitIso (inferInstanceAs E.counit.IsMonoidal))

theorem equivalent_iff_equivalence :
    X.Equivalent Y ↔ Nonempty (Bicategory.Equivalence X Y) := by
  constructor
  · exact fun h => h.map toEquivalence
  · rintro ⟨e⟩
    let E := CategoryTheory.Equivalence.mk e.hom.toFunctor e.inv.toFunctor
      (((forget X X) ⋙ ModuleFunctor.forget).mapIso e.unit)
      (((forget Y Y) ⋙ ModuleFunctor.forget).mapIso e.counit)
    exact ⟨{ e.hom with isEquivalence := E.isEquivalence_functor }⟩

end Crossed
end CatLib.Gauging
