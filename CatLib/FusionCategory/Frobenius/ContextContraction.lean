/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 03:26:33 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.WordContext
public import CatLib.FusionCategory.Frobenius.OuterEndpoints

/-! # Projecting the repeated contraction once

Collapse all terminal units so that every determinant lives on the
same space. A single projection before contraction gives a map of
actual words. Its norm estimate passes unchanged to every outer
context, including those formed by alternating the two filtrations.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.WordCoordinates
open CategoryTheory MonoidalCategory Limits Module ScalarLift
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

section Power
variable {C : Type*} [Category* C] [MonoidalCategory C]

abbrev slots (U : C) (n : ℕ) := actionWord U (𝟙_ C) n

def eraseUnits : ∀ n, slots (𝟙_ C) n ≅ 𝟙_ C
  | 0 => Iso.refl _
  | n+1 => (λ_ (slots (𝟙_ C) n)) ≪≫ eraseUnits n

def collapse {A : C} (l : A ⟶ 𝟙_ C) (n : ℕ) : slots A n ⟶ 𝟙_ C :=
  repeatMap l n ≫ (eraseUnits n).hom

theorem collapse_succ {A : C} (l : A ⟶ 𝟙_ C) (n : ℕ) :
    collapse l (n+1) = (l ▷ slots A n) ≫ (λ_ (slots A n)).hom ≫ collapse l n := by
  change (l ⊗ₘ repeatMap l n) ≫ ((λ_ _).hom ≫ (eraseUnits n).hom) = _
  rw [tensorHom_def, Category.assoc, ← Category.assoc (𝟙_ C ◁ _),
    leftUnitor_naturality, Category.assoc]
  rfl

end Power

variable {k : Type*} [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    {Word : C → Prop} {s : WordMoves Word} {p : PivotalStructure C}
    {w : AbsoluteValue k ℝ≥0} {t : WordCoordinates s p w}
    {F : C ⥤ C} {P B : C} {q : P ⟶ B}

theorem erase_good (t : WordCoordinates s p w) (n : ℕ) : s.good (eraseUnits (C := C) n).hom := by
  induction n with
  | zero => exact s.id s.unit
  | succ n ih => exact s.comp (t.left (actionWord_mem s s.unit s.unit n)) ih

theorem Gain.collapse_bound {d : ℝ≥0} (h : t.Gain d (embed q) (ScalarLift.scalar q))
    (hp : Word P) (n : ℕ)
    (r : slots (P ⊗ (Pᘁ : C)) n ⟶ slots (T q) n)
    (hr : t.norm.size (r ≫ repeatMap (embed q) n) ≤ t.K ^ 18) :
    d ^ n * t.norm.size (r ≫ collapse (ScalarLift.scalar q) n) ≤ t.K ^ 18 := by
  have hx := s.tensor hp (s.dual hp)
  have hx' := actionWord_mem s hx s.unit n
  have hy := actionWord_mem s s.unit s.unit n
  rw [collapse, ← Category.assoc]
  apply le_trans _ ((h.pow hx s.unit n hx' r).trans hr)
  apply mul_le_mul_right
  exact (t.norm.comp_le hx' hy s.unit _ _).trans
    (mul_le_of_le_one_right bot_le (t.norm_good (erase_good t n)))

namespace Context
variable (c : t.Context F)

theorem collapse_bound {d : ℝ≥0} (h : t.Gain d (embed q) (ScalarLift.scalar q))
    (hp : Word P) (n : ℕ) (r : slots (P ⊗ (Pᘁ : C)) n ⟶ slots (T q) n)
    (he : repeatMap (embed q) n ≫ r = 𝟙 _)
    (hr : t.norm.size (r ≫ repeatMap (embed q) n) ≤ t.K ^ 18)
    (j : SimpleClass C) (x : j.rep ⟶ F.obj (slots (T q) n)) :
    d ^ n * c.size (𝟙_ C) j (x ≫ F.map (collapse (ScalarLift.scalar q) n)) ≤
      t.K ^ 18 * c.size _ j (x ≫ F.map (repeatMap (embed q) n)) := by
  have hx := actionWord_mem s (s.tensor hp (s.dual hp)) s.unit n
  have hle := c.bound hx s.unit (r ≫ collapse (ScalarLift.scalar q) n) j
    (x ≫ F.map (repeatMap (embed q) n))
  rw [Category.assoc, ← F.map_comp, ← Category.assoc, he, Category.id_comp] at hle
  apply (mul_le_mul_right hle (d ^ n)).trans
  rw [mul_comm (c.size _ _ _), ← mul_assoc]
  exact mul_le_mul_left (h.collapse_bound hp n r hr) _

end Context
end CatLib.Frobenius.WordCoordinates
