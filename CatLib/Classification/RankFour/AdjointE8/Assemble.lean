/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:12:28 +08:00
-/
module

public import CatLib.Classification.RankFour.AdjointE8.Aligned

/-! # Combining prescribed maps and isomorphisms on the normal summands -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.AdjointE8
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096

namespace Diagram
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [Preadditive C] [Preadditive D] [Preadditive E]
    {A Y : C ⥤ C} {B V : D ⥤ D} (J : Diagram A Y) (K : Diagram B V)
    {X : C} {X' : D} (F : C ⥤ E) (G : D ⥤ E) [F.Additive] [G.Additive]

attribute [local simp] cup_fork fork_cup unit_single unit_mixed single_unit
  single_mixed mixed_unit mixed_single

omit [F.Additive] in
private theorem descA
    (u : G.obj X' ⟶ F.obj X)
    (v : G.obj (B.obj X') ⟶ F.obj (A.obj X)) :
    ∃ r : G.obj (B.obj (B.obj X')) ⟶ F.obj (A.obj (A.obj X)),
      G.map (K.cup.i.app X') ≫ r = u ≫ F.map (J.cup.i.app X) ∧
      G.map (K.fork.i.app X') ≫ r = v ≫ F.map (J.fork.i.app X) := by
  refine ⟨G.map (K.cup.r.app X') ≫ u ≫ F.map (J.cup.i.app X) +
    G.map (K.fork.r.app X') ≫ v ≫ F.map (J.fork.i.app X),?_,?_⟩
  all_goals simp [Preadditive.comp_add,← G.map_comp_assoc,← NatTrans.comp_app]

theorem matchA
    (u : G.obj X' ≅ F.obj X)
    (v : G.obj (B.obj X') ≅ F.obj (A.obj X)) :
    ∃ r : G.obj (B.obj (B.obj X')) ≅ F.obj (A.obj (A.obj X)),
      G.map (K.cup.i.app X') ≫ r.hom = u.hom ≫ F.map (J.cup.i.app X) ∧
      G.map (K.fork.i.app X') ≫ r.hom = v.hom ≫ F.map (J.fork.i.app X) := by
  obtain ⟨f,a1,a2⟩ := J.descA K F G u.hom v.hom
  obtain ⟨g,b1,b2⟩ := K.descA J G F u.inv v.inv
  refine ⟨⟨f,g,?_,?_⟩,a1,a2⟩
  · apply K.testA_map X' G
    all_goals
      rw [← Category.assoc]
      simp [a1,a2,b1,b2]
  · apply J.testA_map X F
    all_goals
      rw [← Category.assoc]
      simp [b1,b2,a1,a2]

omit [F.Additive] in
private theorem descY
    (u : G.obj X' ⟶ F.obj X)
    (v : G.obj (V.obj X') ⟶ F.obj (Y.obj X))
    (w : G.obj (V.obj (B.obj X')) ⟶ F.obj (Y.obj (A.obj X))) :
    ∃ r : G.obj (V.obj (V.obj X')) ⟶ F.obj (Y.obj (Y.obj X)),
      G.map (K.unit.i.app X') ≫ r = u ≫ F.map (J.unit.i.app X) ∧
      G.map (K.single.i.app X') ≫ r = v ≫ F.map (J.single.i.app X) ∧
      G.map (K.mixed.i.app X') ≫ r = w ≫ F.map (J.mixed.i.app X) := by
  refine ⟨G.map (K.unit.r.app X') ≫ u ≫ F.map (J.unit.i.app X) +
    G.map (K.single.r.app X') ≫ v ≫ F.map (J.single.i.app X) +
    G.map (K.mixed.r.app X') ≫ w ≫ F.map (J.mixed.i.app X),?_,?_,?_⟩
  all_goals simp [Preadditive.comp_add,← G.map_comp_assoc,← NatTrans.comp_app]

theorem matchY
    (u : G.obj X' ≅ F.obj X)
    (v : G.obj (V.obj X') ≅ F.obj (Y.obj X))
    (w : G.obj (V.obj (B.obj X')) ≅ F.obj (Y.obj (A.obj X))) :
    ∃ r : G.obj (V.obj (V.obj X')) ≅ F.obj (Y.obj (Y.obj X)),
      G.map (K.unit.i.app X') ≫ r.hom = u.hom ≫ F.map (J.unit.i.app X) ∧
      G.map (K.single.i.app X') ≫ r.hom = v.hom ≫ F.map (J.single.i.app X) ∧
      G.map (K.mixed.i.app X') ≫ r.hom = w.hom ≫ F.map (J.mixed.i.app X) := by
  obtain ⟨f,a1,a2,a3⟩ := J.descY K F G u.hom v.hom w.hom
  obtain ⟨g,b1,b2,b3⟩ := K.descY J G F u.inv v.inv w.inv
  refine ⟨⟨f,g,?_,?_⟩,a1,a2,a3⟩
  · apply K.testY_map X' G
    all_goals
      rw [← Category.assoc]
      simp [a1,a2,a3,b1,b2,b3]
  · apply J.testY_map X F
    all_goals
      rw [← Category.assoc]
      simp [b1,b2,b3,a1,a2,a3]

end Diagram

end CatLib.RankFour.AdjointE8
