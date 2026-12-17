/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:08:59 +08:00
-/
import CatLib.TensorCategory.UnitExtensionTensor

/-! EGNO 4.4.1. Check the two coordinate projections without any braiding. -/
namespace CatLib.UnitExtension
open CategoryTheory MonoidalCategory

universe v u w

section
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {V X Y : C}

example (b : 𝟙_ C ⟶ X) (q : V ⟶ 𝟙_ C) (f : X ⟶ Y) :
    insert b ≫ V ◁ f ≫ proj q Y = q ≫ b ≫ f := by
  rw [insert_naturality_assoc, insert_proj]

example (i : 𝟙_ C ⟶ V) (b : 𝟙_ C ⟶ X) (f : X ⟶ Y) :
    i ≫ insert b ≫ V ◁ f = b ≫ f ≫ incl i Y := by
  rw [i_insert_assoc, incl_naturality]

example (q : V ⟶ 𝟙_ C) (f : X ⟶ Y) (b : 𝟙_ C ⟶ X) :
    insert b ≫ V ◁ f ≫ proj q Y = q ≫ b ≫ f := by
  rw [proj_naturality, insert_proj_assoc]

end

section
variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MultiringCategory k C] {V : C}

include k in
example {i : 𝟙_ C ⟶ V} {q : V ⟶ 𝟙_ C} {w : i ≫ q = 0} (X : C)
    (h : (ShortComplex.mk i q w).ShortExact) : Mono (incl i X) ∧ Epi (proj q X) :=
  ⟨(shortExact k X h).mono_f, (shortExact k X h).epi_g⟩

end

#print axioms incl_naturality
#print axioms proj_naturality
#print axioms incl_proj
#print axioms insert_proj
#print axioms i_insert
#print axioms insert_naturality
#print axioms insert_zero
#print axioms shortExact

end CatLib.UnitExtension
