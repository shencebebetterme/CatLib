/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 07:16:34 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.FrobeniusCartesian
public import CatLib.CategoryTheory.Monoidal.WeakYangBaxter
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Monoidal.Types.Basic

/-! # A counterexample to McCurdy–Street Proposition 3.8

In the cartesian category of sets, resetting both bits to false gives
a weak Yang–Baxter operator. It cannot be obtained by conjugation.
-/

@[expose] public section
namespace CatLib.YangBaxter
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

theorem sets_split : IsIdempotentComplete Type where
  idempotents_split X p e := by
    let Y := {x : X // p x = x}
    let i : Y ⟶ X := ↾Subtype.val
    let r : X ⟶ Y := ↾fun x => ⟨p x,congrArg (fun f : X ⟶ X => f x) e⟩
    refine ⟨Y,i,r,?_,rfl⟩
    ext x
    exact x.property

def reset : Operator Bool := ↾fun _ => (false,false)

theorem reset_weak : Weak reset reset reset where
  idem := rfl
  lax := rfl
  inverse_lax := rfl
  ef := rfl
  fe := rfl
  eg := rfl
  ge := rfl
  fg := rfl
  gf := rfl
  ee_adj := rfl
  ef_adj := rfl
  fe_adj := rfl

theorem reset_not_iso : ¬ IsIso reset := by
  intro h
  have e : ((false,false) : Bool × Bool) = (true,true) :=
    (CategoryTheory.isIso_iff_bijective reset).mp h |>.injective (by rfl)
  contradiction

variable {C : Type*} [Category* C] [MonoidalCategory C]
  (F : C ⥤ Type) [F.LaxMonoidal] [F.OplaxMonoidal] [IsSeparableFrobenius F]
  {A : C}

/-- This excludes any source category and allows transport along a
bijection of the output object with the two-element set. -/
theorem reset_not_conjugate (f : Operator A) [IsIso f] (i : F.obj A ≅ Bool) :
    (i.inv ⊗ₘ i.inv) ≫ image F f ≫ (i.hom ⊗ₘ i.hom) ≠ reset := by
  let j := IsFrobeniusMonoidal.cartesianIso F A A
  let k := (i ⊗ᵢ i).symm ≪≫ j ≪≫ F.mapIso (asIso f) ≪≫ j.symm ≪≫ (i ⊗ᵢ i)
  intro e
  apply reset_not_iso
  rw [← e]
  exact k.isIso_hom

end CatLib.YangBaxter
