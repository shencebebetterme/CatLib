/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:11:43 +08:00
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! # Coordinates on independent cyclic subgroups -/

@[expose] public section
noncomputable section
namespace CatLib.Witt
namespace Coordinates
variable {A : Type*} [AddCommGroup A] {x y : A} {m : ℕ}
    {S T : AddSubgroup A}

/-- Identify a cyclic subgroup by its displayed generator. -/
def cycle (h : addOrderOf x = m) : ZMod m ≃+ AddSubgroup.zmultiples x :=
  zmodAddEquivOfGenerator (g := ⟨x,AddSubgroup.mem_zmultiples x⟩) (by
    intro z
    obtain ⟨i,e⟩ := AddSubgroup.mem_zmultiples_iff.mp z.property
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨i,Subtype.ext e⟩)
    ((Nat.card_zmultiples x).trans h)

theorem cycle_intCast_val (h : addOrderOf x = m) (a : ℤ) :
    (cycle h (a : ZMod m)).val = a • x := by
  rw [cycle,zmodAddEquivOfGenerator_apply_intCast]
  rfl

theorem cycle_val [NeZero m] (h : addOrderOf x = m) (a : ZMod m) :
    (cycle h a).val = a.val • x := by
  have e : ((a.val : ℤ) : ZMod m) = a := by simp
  conv => lhs; arg 1; arg 2; rw [← e]
  rw [cycle_intCast_val,natCast_zsmul]

/-- The coordinates of an infinite cycle are integers. -/
def infiniteCycle (h : addOrderOf x = 0) : ℤ ≃+ AddSubgroup.zmultiples x :=
  cycle h

theorem infiniteCycle_val (h : addOrderOf x = 0) (a : ℤ) :
    (infiniteCycle h a).val = a • x :=
  cycle_intCast_val h a

/-- Addition on disjoint subgroups. -/
def combine (d : Disjoint S T) : S × T ≃+ ↥(S ⊔ T) := by
  let f := (S.subtype.coprod T.subtype).codRestrict (S ⊔ T) (fun a =>
    AddSubgroup.add_mem_sup a.1.property a.2.property)
  refine AddEquiv.ofBijective f ⟨fun _ _ e => AddSubgroup.add_injective_of_disjoint d
    (congrArg Subtype.val e),?_⟩
  intro a
  obtain ⟨x,h,y,g,e⟩ := AddSubgroup.mem_sup.mp a.property
  exact ⟨(⟨x,h⟩,⟨y,g⟩),Subtype.ext e⟩

theorem independent (h : addOrderOf y = 2) (ne : y ∉ S) :
    Disjoint S (AddSubgroup.zmultiples y) := by
  rw [AddSubgroup.disjoint_def]
  intro z hs hz
  obtain ⟨a,e⟩ := (cycle h).surjective ⟨z,hz⟩
  have u := (cycle_val h a).symm.trans (congrArg Subtype.val e)
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a with rfl|rfl
  · exact (show 0 = z by simpa using u).symm
  exact False.elim (ne ((show y = z by simpa [ZMod.val_one] using u).symm ▸ hs))

/-- Adjoin an independent involution to a cyclic subgroup. -/
def pair (h : addOrderOf x = m) (d : addOrderOf y = 2)
    (ne : y ∉ AddSubgroup.zmultiples x)
    (e : T = AddSubgroup.zmultiples x ⊔ AddSubgroup.zmultiples y) :
    ZMod m × ZMod 2 ≃+ T :=
  (((cycle h).prodCongr (cycle d)).trans (combine (independent d ne))).trans
    (AddEquiv.addSubgroupCongr e.symm)

theorem pair_val [NeZero m] (h : addOrderOf x = m) (d : addOrderOf y = 2)
    (ne : y ∉ AddSubgroup.zmultiples x)
    (e : T = AddSubgroup.zmultiples x ⊔ AddSubgroup.zmultiples y)
    (a : ZMod m) (b : ZMod 2) :
    (pair h d ne e (a,b)).val = a.val • x + b.val • y :=
  congrArg₂ (· + ·) (cycle_val h a) (cycle_val d b)

end Coordinates

end CatLib.Witt
