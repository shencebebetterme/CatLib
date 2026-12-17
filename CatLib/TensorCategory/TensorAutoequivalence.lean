/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 02:41:56 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Isomorphic
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.Algebra.Group.MinimalAxioms

/-! # The group of linear tensor autoequivalences up to monoidal isomorphism -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
variable (k : Type*) [Field k] (C : Type*) [Category* C] [MonoidalCategory C]
  [Preadditive C] [Linear k C]

structure LinearTensorAutoequivalence where
  functor : C ⥤ C
  [monoidal : functor.Monoidal]
  [equivalence : functor.IsEquivalence]
  [additive : functor.Additive]
  [linear : functor.Linear k]

attribute [instance] LinearTensorAutoequivalence.monoidal LinearTensorAutoequivalence.equivalence
  LinearTensorAutoequivalence.additive LinearTensorAutoequivalence.linear

namespace LinearTensorAutoequivalence
variable {k C}

instance setoid : Setoid (LinearTensorAutoequivalence k C) where
  r F G := MonoidallyIsomorphic F.functor G.functor
  iseqv := ⟨fun _ => MonoidallyIsomorphic.refl _,MonoidallyIsomorphic.symm,MonoidallyIsomorphic.trans⟩

def inverse (F : LinearTensorAutoequivalence k C) : LinearTensorAutoequivalence k C := by
  let E := F.functor.asEquivalence
  letI : E.functor.Monoidal := F.monoidal
  letI : E.functor.Additive := F.additive
  letI : E.functor.Linear k := F.linear
  letI := E.inverseMonoidal
  exact ⟨E.inverse⟩

end LinearTensorAutoequivalence

def TensorAutEquivClass := Quotient (LinearTensorAutoequivalence.setoid (k := k) (C := C))

namespace TensorAutEquivClass
variable {k C}
local notation "T" => TensorAutEquivClass k C

def of (F : LinearTensorAutoequivalence k C) : T := Quotient.mk _ F

theorem of_eq_iff {F G : LinearTensorAutoequivalence k C} :
    of F = of G ↔ MonoidallyIsomorphic F.functor G.functor := Quotient.eq

instance : One T := ⟨of ⟨𝟭 C⟩⟩
instance : Mul T := ⟨Quotient.map₂ (fun F G => ⟨G.functor ⋙ F.functor⟩)
  (fun F F' (h : MonoidallyIsomorphic F.functor F'.functor) G G'
    (i : MonoidallyIsomorphic G.functor G'.functor) =>
    (i.whiskerRight F.functor).trans (h.whiskerLeft G'.functor))⟩
instance : Inv T := ⟨fun x => of (Quotient.out x).inverse⟩

theorem of_mul (F G : LinearTensorAutoequivalence k C) :
    of F * of G = of ⟨G.functor ⋙ F.functor⟩ := rfl

instance : Group T := Group.ofLeftAxioms
  (by
    intro a b c
    refine Quotient.inductionOn₃ a b c fun F G H => of_eq_iff.mpr ?_
    exact (MonoidallyIsomorphic.assoc H.functor G.functor F.functor).symm)
  (by
    intro a
    refine Quotient.inductionOn a fun F => of_eq_iff.mpr ?_
    exact MonoidallyIsomorphic.rightUnitor F.functor)
  (by
    intro a
    let F := Quotient.out a
    change of F.inverse * a = 1
    rw [← show of F = a from Quotient.out_eq a,of_mul]
    apply of_eq_iff.mpr
    let : F.functor.asEquivalence.functor.Monoidal := F.monoidal
    let := F.functor.asEquivalence.inverseMonoidal
    exact (MonoidallyIsomorphic.unit F.functor.asEquivalence).symm)

end TensorAutEquivClass
end CatLib
