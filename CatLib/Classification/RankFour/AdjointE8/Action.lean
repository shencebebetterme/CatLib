/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:11:22 +08:00
-/
module

public import CatLib.Classification.RankFour.AdjointE8.MoveY
public import CatLib.CategoryTheory.Linear.ActionRelation

/-! # Extension to the four normal input words -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.AdjointE8
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096

open ActionComparison
variable {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [Linear ℂ C] [Linear ℂ D] {F : C ⥤ D}
    {A Y : C ⥤ C} {B V : D ⥤ D} {J : Diagram A Y} {K : Diagram B V}
    {p : F ⋙ B ≅ A ⋙ F} {q : F ⋙ V ≅ Y ⋙ F}
    {X : C} {X' : D} {x : X' ≅ F.obj X}
local infixl:77 " ⊙ " => ActionComparison.step


namespace Diagram

/-- The four mixed squares expressed as equations between natural transformations. -/
structure MixedAt (J : Diagram A Y) (K : Diagram B V) (p : F ⋙ B ≅ A ⋙ F)
    (q : F ⋙ V ≅ Y ⋙ F) (X : C) : Prop where
  pass : At (mul p q) (mul q p) J.pass.hom K.pass.hom X
  unit : At (one F) (mul q q) J.unit.i K.unit.i X
  single : At q (mul q q) J.single.i K.single.i X
  mixed : At (mul p q) (mul q q) J.mixed.i K.mixed.i X

structure AllAt (J : Diagram A Y) (K : Diagram B V) (p : F ⋙ B ≅ A ⋙ F)
    (q : F ⋙ V ≅ Y ⋙ F) (X : C) : Prop extends MixedAt J K p q X where
  cup : At (one F) (mul p p) J.cup.i K.cup.i X
  fork : At p (mul p p) J.fork.i K.fork.i X

omit [Linear ℂ C] [Linear ℂ D] in
theorem mixedAt_iff (x : X' ≅ F.obj X) : J.MixedAt K p q X ↔ J.MixedSquare K p q x := by
  constructor
  · intro h
    have a := (at_iff x _ _ _ _).mp h.pass
    have b := (at_iff x _ _ _ _).mp h.unit
    have c := (at_iff x _ _ _ _).mp h.single
    have d := (at_iff x _ _ _ _).mp h.mixed
    simp only [step_one,step_mul] at a b c d
    exact ⟨a,b,c,d⟩
  · intro h
    constructor
    · rw [at_iff x,step_mul,step_mul]; exact h.pass
    · rw [at_iff x,step_one,step_mul]; exact h.unit
    · rw [at_iff x,step_mul]; exact h.single
    · rw [at_iff x,step_mul,step_mul]; exact h.mixed

omit [Linear ℂ C] [Linear ℂ D] in
theorem allAt_iff (x : X' ≅ F.obj X) : J.AllAt K p q X ↔ J.Aligned K p q x := by
  constructor
  · intro h
    refine ⟨⟨?_,?_⟩,(mixedAt_iff x).mp h.toMixedAt⟩
    · simpa only [step_one,step_mul] using (at_iff x _ _ _ _).mp h.cup
    · simpa only [step_mul] using (at_iff x _ _ _ _).mp h.fork
  · intro h
    refine ⟨(mixedAt_iff x).mpr h.toMixedSquare,?_,?_⟩
    · rw [at_iff x,step_one,step_mul]; exact h.cup
    · rw [at_iff x,step_mul]; exact h.fork

variable {M : Coefficients} (H : J.Recouples M) (G : K.Recouples M)
    [F.Additive] [F.Linear ℂ]

variable [B.Additive] [V.Additive]
include H G

theorem allAt_four (k : J.Aligned K p q x) (w : J.MixedSquare K p q (x ⊙ p)) :
    J.AllAt K p q X ∧ J.AllAt K p q (A.obj X) ∧ J.AllAt K p q (Y.obj X) ∧
    J.AllAt K p q (Y.obj (A.obj X)) := by
  have u : J.MixedAt K p q X := (mixedAt_iff x).mpr k.toMixedSquare
  have a : J.MixedAt K p q (A.obj X) := (mixedAt_iff (x ⊙ p)).mpr w
  have t : J.cup.r.app X ≫ J.cup.i.app X + J.fork.r.app X ≫ J.fork.i.app X =
      𝟙 (A.obj (A.obj X)) := NatTrans.congr_app J.totalA X
  have b : J.MixedAt K p q (A.obj (A.obj X)) :=
    ⟨At.two t u.pass a.pass,At.two t u.unit a.unit,At.two t u.single a.single,At.two t u.mixed a.mixed⟩
  have aa : J.Aligned K p q (x ⊙ p) := ⟨GoldenSquare.next H G k.toGoldenSquare,w⟩
  exact ⟨(allAt_iff x).mpr k,(allAt_iff (x ⊙ p)).mpr aa,
    (allAt_iff (x ⊙ q)).mpr (Aligned.nextY H G k w),
    (allAt_iff (x ⊙ p ⊙ q)).mpr (Aligned.nextY H G aa ((mixedAt_iff (x ⊙ p ⊙ p)).mp b))⟩

end Diagram

end CatLib.RankFour.AdjointE8
