/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:07:15 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.TransportSquare
public import CatLib.CategoryTheory.Linear.Whiskering

/-! # Comparing morphisms under intertwined endofunctors

For objects equipped with comparisons to their images under F, a square
says that two morphisms correspond. A natural intertwiner sends squares
to squares. Jointly epimorphic families can test the result on summands.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D}
    {X Y : C} {X' Y' : D} {U : C ⥤ C} {U' : D ⥤ D}

namespace ActionComparison
/-- Apply one generator of the action to an object comparison. -/
def step (a : X' ≅ F.obj X) (p : F ⋙ U' ≅ U ⋙ F) :
    U'.obj X' ≅ F.obj (U.obj X) := U'.mapIso a ≪≫ p.app X

end ActionComparison

namespace TransportSquare.Commutes
open ActionComparison
theorem map {a : X' ≅ F.obj X} {b : Y' ≅ F.obj Y} {f : X ⟶ Y} {g : X' ⟶ Y'}
    (h : Commutes a b f g) (p : F ⋙ U' ≅ U ⋙ F) :
    Commutes (step a p) (step b p) (U.map f) (U'.map g) := by
  unfold Commutes at *
  change U'.map g ≫ U'.map b.hom ≫ _ = (U'.map a.hom ≫ _) ≫ _
  rw [← U'.map_comp_assoc,h,U'.map_comp,assoc,assoc]
  exact congrArg (U'.map a.hom ≫ ·) (p.hom.naturality f)

end TransportSquare.Commutes

namespace ActionComparison
section
variable [Preadditive D]

/-- A two-summand identity decomposition detects maps out of the target. -/
theorem testTwo {B R S : D} {i : R ⟶ B} {j : S ⟶ B} {p : B ⟶ R} {q : B ⟶ S}
    (h : p ≫ i + q ≫ j = 𝟙 B) {M : D} {x y : B ⟶ M}
    (a : i ≫ x = i ≫ y) (b : j ≫ x = j ≫ y) : x = y := by
  calc
    x = (p ≫ i + q ≫ j) ≫ x := by rw [h,id_comp]
    _ = (p ≫ i + q ≫ j) ≫ y := by simp only [Preadditive.add_comp,assoc,a,b]
    _ = y := by rw [h,id_comp]

/-- A three-summand identity decomposition detects maps out of the target. -/
theorem testThree {B R S T : D} {i : R ⟶ B} {j : S ⟶ B} {l : T ⟶ B}
    {p : B ⟶ R} {q : B ⟶ S} {r : B ⟶ T}
    (h : p ≫ i + q ≫ j + r ≫ l = 𝟙 B) {M : D} {x y : B ⟶ M}
    (a : i ≫ x = i ≫ y) (b : j ≫ x = j ≫ y) (c : l ≫ x = l ≫ y) : x = y := by
  calc
    x = (p ≫ i + q ≫ j + r ≫ l) ≫ x := by rw [h,id_comp]
    _ = (p ≫ i + q ≫ j + r ≫ l) ≫ y := by simp only [Preadditive.add_comp,assoc,a,b,c]
    _ = y := by rw [h,id_comp]

end

end ActionComparison
end CatLib
