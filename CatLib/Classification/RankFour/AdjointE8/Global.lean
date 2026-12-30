/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:14:28 +08:00
-/
module

public import CatLib.Classification.RankFour.AdjointE8.Action
public import CatLib.Classification.RankFour.AdjointE8.Initial

/-! # The intertwiners identify the six inclusions at every object -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.AdjointE8
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096

open ActionComparison FourWords
variable {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [Linear ℂ C] [Linear ℂ D] {F : C ⥤ D}
    {A Y : C ⥤ C} {B V : D ⥤ D} {X : C} {X' : D}
local infixl:77 " ⊙ " => ActionComparison.step

namespace Diagram

variable (J : Diagram A Y) (K : Diagram B V)
    (d : SchurGenerators ℂ (Fin 4) C) (h : d.obj = words A Y X)
    [F.Additive] [F.Linear ℂ] [A.Additive] [A.Linear ℂ] [Y.Additive] [Y.Linear ℂ]
    [B.Additive] [B.Linear ℂ] [V.Additive] [V.Linear ℂ]
    (x : X' ≅ F.obj X) (a : B.obj X' ≅ F.obj (A.obj X))
    (m : V.obj (B.obj X') ≅ F.obj (Y.obj (A.obj X))) (y : V.obj X' ≅ F.obj (Y.obj X))

include d h x a m y

set_option maxHeartbeats 2300000

/-- Intertwining the two generators extends simultaneously across all six
elementary inclusions. This is stronger than matching their fusion graphs. -/
theorem global {M : Coefficients} (H : J.Recouples M) (G : K.Recouples M) :
    ∃ (p : F ⋙ B ≅ A ⋙ F) (q : F ⋙ V ≅ Y ⋙ F), ∀ Z, J.AllAt K p q Z := by
  obtain ⟨p,q,k,w⟩ := J.initial K d h x a m y
  obtain ⟨u,g,b,v⟩ := allAt_four H G k w
  have t (i : Fin 4) : J.AllAt K p q (d.obj i) := by
    rw [h]
    fin_cases i
    · exact u
    · exact g
    · exact v
    · exact b
  exact ⟨p,q,fun Z => ⟨⟨At.of_generators d (fun i => (t i).pass) Z,At.of_generators d (fun i => (t i).unit) Z,
    At.of_generators d (fun i => (t i).single) Z,At.of_generators d (fun i => (t i).mixed) Z⟩,
    At.of_generators d (fun i => (t i).cup) Z,At.of_generators d (fun i => (t i).fork) Z⟩⟩

end Diagram

end CatLib.RankFour.AdjointE8
