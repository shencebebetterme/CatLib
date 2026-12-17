/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 04:10:15 +08:00
-/
module

public import CatLib.TensorCategory.BraidedAutoequivalence
public import CatLib.CategoryTheory.Monoidal.Isomorphic
public import Mathlib.Algebra.Group.Subgroup.Basic

/-! # Braided autoequivalences trivializable on a tensor functor -/

@[expose] public section
noncomputable section
namespace CatLib.BraidedAutEquivClass
open CategoryTheory
open MonoidallyIsomorphic
variable (k : Type*) [CommSemiring k] {A C : Type*} [Category* A] [Category* C]
  [MonoidalCategory A] [MonoidalCategory C] [BraidedCategory C]
  [Preadditive C] [Linear k C] (I : A ⥤ C) [I.Monoidal]
set_option backward.isDefEq.respectTransparency false

/-- Triviality is witnessed by a monoidal natural isomorphism on the whole source. -/
def trivialOn : Subgroup (BraidedAutEquivClass k C) where
  carrier := {x | ∃ F : LinearBraidedEquivalence k C C,
    of F = x ∧ MonoidallyIsomorphic (I ⋙ F.equiv.functor) I}
  one_mem' := ⟨LinearBraidedEquivalence.refl,rfl,rightUnitor I⟩
  mul_mem' := by
    rintro _ _ ⟨F,rfl,h⟩ ⟨G,rfl,t⟩
    exact ⟨G.trans F,rfl,(assoc I G.equiv.functor F.equiv.functor).symm.trans
      ((t.whiskerRight F.equiv.functor).trans h)⟩
  inv_mem' := by
    rintro _ ⟨F,rfl,h⟩
    let := F.equiv.inverseMonoidal
    exact ⟨F.symm,of_symm F,(h.symm.whiskerRight F.equiv.inverse).trans
      ((assoc I _ _).trans (((unit F.equiv).symm.whiskerLeft I).trans (rightUnitor I)))⟩

theorem mem_trivialOn (F : LinearBraidedEquivalence k C C) :
    of F ∈ trivialOn k I ↔ MonoidallyIsomorphic (I ⋙ F.equiv.functor) I := by
  refine ⟨?_,fun h => ⟨F,rfl,h⟩⟩
  rintro ⟨G,e,t⟩
  have h : MonoidallyIsomorphic F.equiv.functor G.equiv.functor := of_eq_iff.mp e.symm
  exact (h.whiskerLeft I).trans t

end CatLib.BraidedAutEquivClass
