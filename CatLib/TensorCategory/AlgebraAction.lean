/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:21:06 +08:00
-/
module

public import CatLib.TensorCategory.BraidedAutoequivalence
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.CategoryTheory.Skeletal
public import Mathlib.GroupTheory.GroupAction.Defs

/-! # The action of braided equivalences on algebra objects

The action on the skeleton of all algebra objects does not require
semisimplicity, separability or commutativity of the algebras.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [CommSemiring k] {C D A : Type*} [Category* C] [Category* D] [Category* A]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory A]
    [BraidedCategory C] [BraidedCategory D] [BraidedCategory A]
    [Preadditive C] [Linear k C] [Preadditive D] [Linear k D] [Preadditive A] [Linear k A]

namespace LinearBraidedEquivalence

/-- A braided equivalence acts on isomorphism classes of algebras. -/
def algebraClasses (F : LinearBraidedEquivalence k C D) :
    Skeleton (Mon C) ≃ Skeleton (Mon D) :=
  letI := F.equiv.inverseMonoidal
  F.equiv.mapMon.skeletonEquiv

@[simp] theorem algebraClasses_of (F : LinearBraidedEquivalence k C D) (X : Mon C) :
    F.algebraClasses (toSkeleton X) = toSkeleton (F.equiv.functor.mapMon.obj X) :=
  F.equiv.functor.mapMon.mapSkeleton_obj_toSkeleton X

@[simp] theorem refl_algebraClasses (x : Skeleton (Mon C)) :
    (refl (k := k) (C := C)).algebraClasses x = x := by
  induction x using Quotient.inductionOn with
  | h X =>
    rw [algebraClasses_of]
    exact congr_toSkeleton_of_iso (Functor.mapMonIdIso.app X)

@[simp] theorem trans_algebraClasses (F : LinearBraidedEquivalence k C D)
    (G : LinearBraidedEquivalence k D A) (x : Skeleton (Mon C)) :
    (F.trans G).algebraClasses x = G.algebraClasses (F.algebraClasses x) := by
  induction x using Quotient.inductionOn with
  | h X =>
    rw [algebraClasses_of, algebraClasses_of, algebraClasses_of]
    exact congr_toSkeleton_of_iso
      ((Functor.mapMonCompIso (F := F.equiv.functor) (G := G.equiv.functor)).app X)

theorem Isomorphic.algebraClasses {F G : LinearBraidedEquivalence k C D}
    (h : F.Isomorphic G) : F.algebraClasses = G.algebraClasses := by
  obtain ⟨e, _⟩ := h
  ext x
  induction x using Quotient.inductionOn with
  | h X =>
    rw [algebraClasses_of, algebraClasses_of]
    exact congr_toSkeleton_of_iso ((Functor.mapMonNatIso e).app X)

end LinearBraidedEquivalence

namespace BraidedAutEquivClass

def algebra (a : BraidedAutEquivClass k C) : Equiv.Perm (Skeleton (Mon C)) :=
  Quotient.lift (fun F : LinearBraidedEquivalence k C C => F.algebraClasses)
    (fun _ _ h => LinearBraidedEquivalence.Isomorphic.algebraClasses h) a

instance : MulAction (BraidedAutEquivClass k C) (Skeleton (Mon C)) where
  smul a x := a.algebra x
  one_smul x := LinearBraidedEquivalence.refl_algebraClasses x
  mul_smul a b x := by
    refine Quotient.inductionOn₂ a b ?_
    intro F G
    exact G.trans_algebraClasses F x

@[simp] theorem of_smul_algebra (F : LinearBraidedEquivalence k C C)
    (x : Skeleton (Mon C)) : of F • x = F.algebraClasses x := rfl

theorem mem_algebra_orbit (x y : Skeleton (Mon C)) :
    y ∈ MulAction.orbit (BraidedAutEquivClass k C) x ↔
      ∃ F : LinearBraidedEquivalence k C C, F.algebraClasses x = y := by
  rw [MulAction.mem_orbit_iff]
  refine ⟨?_, fun ⟨F, h⟩ => ⟨of F, h⟩⟩
  rintro ⟨a, h⟩
  revert h
  refine Quotient.inductionOn a ?_
  exact fun F h => ⟨F, h⟩

/-- Membership in the orbit after any fixed identification of the two
categories is independent of that identification. -/
theorem transported_algebra_orbit (E : LinearBraidedEquivalence k C D)
    (x : Skeleton (Mon C)) (y : Skeleton (Mon D)) :
    y ∈ MulAction.orbit (BraidedAutEquivClass k D) (E.algebraClasses x) ↔
      ∃ F : LinearBraidedEquivalence k C D, F.algebraClasses x = y := by
  rw [mem_algebra_orbit]
  constructor
  · rintro ⟨F, h⟩
    exact ⟨E.trans F, (E.trans_algebraClasses F x).trans h⟩
  · rintro ⟨F, h⟩
    refine ⟨E.symm.trans F, ?_⟩
    rw [LinearBraidedEquivalence.trans_algebraClasses]
    change F.algebraClasses (E.algebraClasses.symm _) = _
    rwa [Equiv.symm_apply_apply]

/-- Transporting algebra classes to a common braided category gives the
same orbit precisely when a braided equivalence identifies the algebras. -/
theorem common_algebra_orbit (F : LinearBraidedEquivalence k C A)
    (G : LinearBraidedEquivalence k D A) (x : Skeleton (Mon C)) (y : Skeleton (Mon D)) :
    G.algebraClasses y ∈ MulAction.orbit (BraidedAutEquivClass k A) (F.algebraClasses x) ↔
      ∃ E : LinearBraidedEquivalence k C D, E.algebraClasses x = y := by
  rw [transported_algebra_orbit]
  constructor
  · rintro ⟨H, h⟩
    refine ⟨H.trans G.symm, ?_⟩
    rw [LinearBraidedEquivalence.trans_algebraClasses, h]
    exact G.algebraClasses.symm_apply_apply _
  · rintro ⟨H, h⟩
    exact ⟨H.trans G, (H.trans_algebraClasses G x).trans (congrArg G.algebraClasses h)⟩

end BraidedAutEquivClass
end CatLib
