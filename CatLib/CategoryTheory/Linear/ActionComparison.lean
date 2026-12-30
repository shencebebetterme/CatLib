/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:07:15 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.Whiskering

/-! # Comparing morphisms under intertwined endofunctors

For objects equipped with comparisons to their images under F, a square
says that two morphisms correspond. A natural intertwiner sends squares
to squares. Jointly epimorphic families can test the result on summands.
-/

@[expose] public section
noncomputable section
namespace CatLib.ActionComparison
open CategoryTheory Category
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D}
    {X Y Z T : C} {X' Y' Z' T' : D} {U V : C ⥤ C} {U' V' : D ⥤ D}

/-- Apply one generator of the action to an object comparison. -/
def step (a : X' ≅ F.obj X) (p : F ⋙ U' ≅ U ⋙ F) :
    U'.obj X' ≅ F.obj (U.obj X) := U'.mapIso a ≪≫ p.app X

/-- The specified object comparisons identify the two morphisms. -/
def Square (a : X' ≅ F.obj X) (b : Y' ≅ F.obj Y) (f : X ⟶ Y) (g : X' ⟶ Y') :=
  g ≫ b.hom = a.hom ≫ F.map f

variable {a : X' ≅ F.obj X} {b : Y' ≅ F.obj Y} {c : Z' ≅ F.obj Z}
    {f : X ⟶ Y} {g : X' ⟶ Y'} {r : Y ⟶ Z} {s : Y' ⟶ Z'}

namespace Square

theorem comp (h : Square a b f g) (k : Square b c r s) :
    Square a c (f ≫ r) (g ≫ s) := by
  unfold Square at *
  rw [assoc,k,← assoc,h,assoc,F.map_comp]

theorem congr (h : Square a b f g) {f' : X ⟶ Y} {g' : X' ⟶ Y'}
    (e : f' = f) (d : g' = g) : Square a b f' g' := e.symm ▸ d.symm ▸ h

theorem map (h : Square a b f g) (p : F ⋙ U' ≅ U ⋙ F) :
    Square (step a p) (step b p) (U.map f) (U'.map g) := by
  unfold Square at *
  change U'.map g ≫ U'.map b.hom ≫ _ = (U'.map a.hom ≫ _) ≫ _
  rw [← U'.map_comp_assoc,h,U'.map_comp,assoc,assoc]
  exact congrArg (U'.map a.hom ≫ ·) (p.hom.naturality f)

theorem pre (h : Square a b f g) (k : Square a c (f ≫ r) (g ≫ s)) :
    g ≫ s ≫ c.hom = g ≫ b.hom ≫ F.map r := by
  unfold Square at *
  rw [← assoc,k,F.map_comp,← assoc g,h,assoc]

theorem pre_comp {d : T' ≅ F.obj T} {m : Z ⟶ T} {n : Z' ⟶ T'}
    (h : Square a b f g) (k : Square b c r s)
    (t : Square a d (f ≫ r ≫ m) (g ≫ s ≫ n)) :
    g ≫ s ≫ n ≫ d.hom = g ≫ s ≫ c.hom ≫ F.map m := by
  simpa only [assoc] using (h.comp k).pre
    (r := m) (s := n) (by simpa only [Square,assoc] using t)

theorem cancel [Epi g] (h : Square a b f g) (k : Square a c (f ≫ r) (g ≫ s)) :
    Square b c r s := (cancel_epi g).mp (h.pre k)

variable [Preadditive C] [Preadditive D] [F.Additive]

theorem add {f' : X ⟶ Y} {g' : X' ⟶ Y'} (h : Square a b f g) (k : Square a b f' g') :
    Square a b (f+f') (g+g') := by
  unfold Square at *
  rw [Preadditive.add_comp,h,k,F.map_add,Preadditive.comp_add]

omit [F.Additive] in
theorem smul {K : Type*} [Semiring K] [Linear K C] [Linear K D] [F.Linear K]
    (r : K) (h : Square a b f g) : Square a b (r • f) (r • g) := by
  unfold Square at *
  rw [Linear.smul_comp,h,F.map_smul,Linear.comp_smul]

end Square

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

end CatLib.ActionComparison
