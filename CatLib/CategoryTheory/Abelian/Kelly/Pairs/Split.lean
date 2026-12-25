/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 15:46:24 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Kelly.Pairs.Lex
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic


/-! # Absolute finite colimits for semisimple abelian inputs

The other factor and the target need not be abelian. The argument
exhibits a splitting of a chosen cokernel together with a factorization
of the complementary idempotent.
-/

@[expose] public section
noncomputable section
namespace CatLib.Kelly.Pairs
open CategoryTheory Category Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u v w
open Sketch LinearTensorProduct



section

variable {C : Type u} [SmallCategory C] [Abelian C] [∀ X : C, Projective X]
  {P : Type v} [Category.{u} P] [Preadditive P]

/-- A splitting contracting the exact sequence at its last two terms. -/
theorem splitting {A B : C} (f : A ⟶ B) :
    ∃ (s : cokernel f ⟶ B) (d : B ⟶ A), s ≫ cokernel.π f = 𝟙 _ ∧
      d ≫ f = 𝟙 B - cokernel.π f ≫ s := by
  let p := cokernel.π f
  let s := Projective.factorThru (𝟙 _) p
  have hs : s ≫ p = 𝟙 _ := Projective.factorThru_comp _ _
  let t := 𝟙 B - p ≫ s
  have ht : t ≫ p = 0 := by
    dsimp only [t]
    rw [Preadditive.sub_comp,assoc,hs,comp_id,id_comp,sub_self]
  let a := kernel.lift p t ht
  refine ⟨s,Projective.factorThru a (Abelian.factorThruImage f),hs,?_⟩
  have h := congrArg (· ≫ Abelian.image.ι f) (Projective.factorThru_comp a
    (Abelian.factorThruImage f))
  rw [assoc,Abelian.image.fac] at h
  exact h.trans (kernel.lift_ι _ _ _)

theorem absolute (F : C ⥤ P) [F.Additive] : PreservesFiniteColimits F := by
  apply (preserves_iff _).mpr
  intro A B f Z a ha
  obtain ⟨s,d,hs,hd⟩ := splitting f
  have h : F.map (cokernel.π f) ≫ F.map s ≫ a = a := by
    have e : F.map (d ≫ f) ≫ a = 0 := by rw [F.map_comp,assoc,ha,comp_zero]
    rw [hd,F.map_sub,Preadditive.sub_comp,F.map_id,id_comp,F.map_comp,assoc] at e
    exact (sub_eq_zero.mp e).symm
  refine ⟨F.map s ≫ a,h,fun b hb => ?_⟩
  rw [← show F.map (cokernel.π f) ≫ b = a from hb,← assoc,← F.map_comp,hs,F.map_id,id_comp]

end

variable (k : Type u) [CommRing k] (C D : Type u) [SmallCategory C] [SmallCategory D]
  [Abelian C] [Abelian D] [Linear k C] [Linear k D]
  [∀ X : C, Projective X] [∀ Y : D, Projective Y]

/-- Remark 9 under semisimplicity, with no flatness hypothesis. -/
theorem semisimple : (χ k C D).Full ∧ (χ k C D).Faithful :=
  (embedding_iff k C D).mpr ⟨fun _ => absolute _,fun _ => absolute _⟩

end CatLib.Kelly.Pairs
