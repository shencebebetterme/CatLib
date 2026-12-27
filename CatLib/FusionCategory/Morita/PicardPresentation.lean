/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:00:41 +08:00
-/
module

public import CatLib.FusionCategory.Morita.PicardPositiveTensor

@[expose] public section

/-!
# Positive presentations of invertible bimodules

A module and a specified identification of its positive bimodule with the
given one. They allow us to recognize, in the Brauer–Picard groupoid,
exactly the changes respecting the positive central structure.
-/

noncomputable section

namespace CatLib.PicardModule
open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Prod Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u
variable {k : Type u} [Field k] [IsAlgClosed k]
  {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]

/-- A positive module presentation of a given bimodule. -/
structure Presentation (X : BrauerPicard k C) where
  left : PicardModule k C
  identify : X ⟶ left.positiveBimodule

/-- The tautological presentation has identity comparison. -/
def presentation (M : PicardModule k C) : Presentation M.positiveBimodule :=
  ⟨M, 𝟙 _⟩

namespace Presentation

variable {X Y Z : BrauerPicard k C} (A : Presentation X) (B : Presentation Y)
local notation "F" => toBrauerPicard k C

/-- A change is positive when it comes from a module equivalence. -/
def Lifts (f : X ⟶ Y) : Prop :=
  ∃ e : A.left ⟶ B.left, f ≫ B.identify = A.identify ≫ (F).map e

theorem lifts_identify : A.Lifts A.left.presentation A.identify :=
  ⟨𝟙 _, by rw [(F).map_id]; rfl⟩

variable {A B} {D : Presentation Z} {f : X ⟶ Y} {g : Y ⟶ Z}

theorem Lifts.comp (a : A.Lifts B f) (b : B.Lifts D g) : A.Lifts D (f ≫ g) := by
  obtain ⟨e,r⟩ := a
  obtain ⟨d,s⟩ := b
  exact ⟨e ≫ d, by rw [Functor.map_comp, Category.assoc, s, ← Category.assoc, r,
    Category.assoc]⟩

theorem Lifts.symm (a : A.Lifts B f) : B.Lifts A (inv f) := by
  obtain ⟨e,r⟩ := a
  refine ⟨inv e, ?_⟩
  rw [Functor.map_inv, IsIso.inv_comp_eq, ← Category.assoc, r]
  simp

theorem Lifts.of_map {M N : PicardModule k C} (e : M ⟶ N) :
    M.presentation.Lifts N.presentation ((F).map e) :=
  ⟨e, by simp [presentation]⟩

theorem Lifts.eq_map {M N : PicardModule k C} {t : M.positiveBimodule ⟶ N.positiveBimodule}
    (a : M.presentation.Lifts N.presentation t) :
    ∃ e : M ⟶ N, (F).map e = t := by
  obtain ⟨e,h⟩ := a
  exact ⟨e, by simpa [presentation] using h.symm⟩

end Presentation

end CatLib.PicardModule
