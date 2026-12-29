/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:47:41 +08:00
-/
module

public import CatLib.FusionCategory.Witt.PrimitiveTwists
public import CatLib.TensorCategory.Functor.Equivalence.Laws
import CatLib.Modular.TwistTransport
import CatLib.TensorCategory.Ribbon.EquivalenceTransport
import CatLib.FusionCategory.Grothendieck.EquivalentTables

/-! # Unlabelled adjoint recognition in arbitrary universes

Each primitive twist identifies a unique braided category, and every
braided equivalence automatically preserves the ribbon structures.
-/

@[expose] public section
noncomputable section
namespace CatLib.Witt.PrimitiveRule
open CategoryTheory FusionTable FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {m n : ℕ} {F : PrimitiveFamily m} {t : FusionTable n} {i : Fin n} {d : ℕ}
    (a : PrimitiveRule F t i d)
    (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    {C D : Type*} [Category* C] [Category* D] [FusionCategory k C] [FusionCategory k D]
    [BraidedCategory C] [BraidedCategory D]
    (e : Fin n ≃ SimpleClass C) (h : categoryTable k e = t) (r : RibbonStructure C)
    (f : Fin n ≃ SimpleClass D) (g : categoryTable k f = t) (s : RibbonStructure D)
include a h

/-- No nondegeneracy or ribbon hypothesis is needed on the input category. -/
theorem unique_form :
    ∃! z, Nonempty (LinearBraidedEquivalence k C (a.model k z).C) :=
  (a.classificationByTwist k).unique_realization
    (relabels_iff_exists_categoryTable.mpr ⟨e,h⟩) (a.nondegenerate_over k e h)

theorem measured {z : {z : k // IsPrimitiveRoot z m}}
    (E : LinearBraidedEquivalence k C (a.model k z).C) : twistScalar k r (e i) = z.val := by
  let b := RibbonStructure.equivOfBraided E.equiv r
  have u := RibbonStructure.map_equivOfBraided E.equiv r
  exact (twistScalar_map_equivalence (k:=k) r b E.equiv u (e i)).symm.trans
    (a.model_twist k z _ ((categoryTable_of_equivalence E.equiv e).trans h) b)

theorem primitive : IsPrimitiveRoot (twistScalar k r (e i)) m := by
  obtain ⟨z,⟨E⟩,_⟩ := a.unique_form k e h
  rw [a.measured k e h r E]
  exact z.property

theorem identify (z : {z : k // IsPrimitiveRoot z m}) :
    Nonempty (LinearBraidedEquivalence k C (a.model k z).C) ↔ twistScalar k r (e i) = z.val := by
  refine ⟨fun ⟨E⟩ => a.measured k e h r E,fun w => ?_⟩
  obtain ⟨y,⟨E⟩,_⟩ := a.unique_form k e h
  have u : z = y := Subtype.ext (w.symm.trans (a.measured k e h r E))
  exact u.symm ▸ ⟨E⟩

include g

theorem braided_iff :
    TensorCategory.IsBraidedEquivalent k C D ↔ twistScalar k r (e i) = twistScalar k s (f i) := by
  rw [TensorCategory.isBraidedEquivalent_iff_nonempty]
  obtain ⟨z,⟨U⟩,_⟩ := a.unique_form k f g
  rw [a.measured k f g s U,← a.identify k e h r z]
  exact ⟨fun ⟨E⟩ => ⟨E.trans U⟩,fun ⟨E⟩ => ⟨E.trans U.symm⟩⟩

omit g in
theorem preserves_twist (E : LinearBraidedEquivalence k C D) (X : C) :
    E.equiv.functor.map (r.θ.hom.app X) = s.θ.hom.app (E.equiv.functor.obj X) := by
  obtain ⟨u⟩ := a.unique_ribbon k e h
  rw [Subsingleton.elim r (s.pullback E.equiv.functor)]
  exact s.map_pullback E.equiv.functor X

theorem ribbon_iff :
    RibbonStructure.EquivalentOver k r s ↔ twistScalar k r (e i) = twistScalar k s (f i) := by
  rw [← a.braided_iff k e h r f g s,TensorCategory.isBraidedEquivalent_iff_nonempty]
  exact ⟨fun ⟨E,_⟩ => ⟨E⟩,fun ⟨E⟩ => ⟨E,a.preserves_twist k e h r s E⟩⟩

end CatLib.Witt.PrimitiveRule
