/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 21:29:06 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ScalarPullback

/-! # Iterating a loss in scalar lifting

In §7 of Hexagon 2612.01644v2 the source of a test map may be any
word. This freedom allows bending extra output strands back into
the input, even if the intermediate object is not a word. The
corresponding norm comparison is stable under arbitrary tensor
products. No half-braiding on a subobject is required.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory FusionCenter
open scoped NNReal
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    {p : PivotalStructure C} {Word : C → Prop} {s : WordMoves Word}
    {v : AbsoluteValue k ℝ≥0} {X Y Z U V A B : C}

namespace WordCoordinates
variable (t : WordCoordinates s p v)

include t in
theorem left (hx : Word X) : s.good (λ_ X).hom := by
  obtain ⟨c, hc⟩ := s.cross hx
  have eq : (c.β (𝟙_ C)).hom = (ρ_ X).hom ≫ (λ_ X).inv := halfBraiding_unit ⟨X, c⟩
  have h : (c.β (𝟙_ C)).inv ≫ (ρ_ X).hom = (λ_ X).hom := by
    rw [Iso.inv_comp_eq, eq, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← h]
  exact s.comp (hc s.unit).2 (t.right hx)

/-- Bending a left output back to an input is an isometry. -/
theorem norm_curry (hx : Word X) (hy : Word Y) (hz : Word Z) (f : (Yᘁ : C) ⊗ X ⟶ Z) :
    t.norm.size (tensorLeftHomEquiv X Y (Yᘁ : C) Z f) = t.norm.size f := by
  have hd := s.dual hy
  have hdx := s.tensor hd hx
  have hyz := s.tensor hy hz
  refine le_antisymm ?_ ?_
  · have h : s.good (η_ Y (Yᘁ) ▷ X) := by
      rw [← tensorHom_id]
      exact s.prod (t.cup hy) (s.id hx)
    have h' := s.comp (t.leftInv hx) (s.comp h (s.assoc hy hd hx).1)
    change t.norm.size ((λ_ X).inv ≫ η_ Y (Yᘁ) ▷ X ≫ (α_ Y (Yᘁ : C) X).hom ≫ Y ◁ f) ≤ _
    rw [← Category.assoc, ← Category.assoc]
    refine (t.norm.comp_le hx (s.tensor hy hdx) hyz _ _).trans ?_
    rw [Category.assoc, ← id_tensorHom, t.norm.tensor_eq hy hy hdx hz]
    exact (mul_le_of_le_one_left bot_le (t.norm_good h')).trans
      (mul_le_of_le_one_left bot_le (t.norm.id_le hy))
  · let e := tensorLeftHomEquiv X Y (Yᘁ : C) Z
    have h : s.good (ε_ Y (Yᘁ) ▷ Z) := by
      rw [← tensorHom_id]
      exact s.prod (t.eval hy) (s.id hz)
    have h' := s.comp (s.assoc hd hy hz).2 (s.comp h (t.left hz))
    conv_lhs => rw [← e.symm_apply_apply f]
    refine (t.norm.comp_le hdx (s.tensor hd hyz) hz ((Yᘁ : C) ◁ e f)
      ((α_ (Yᘁ : C) Y Z).inv ≫ ε_ Y (Yᘁ) ▷ Z ≫ (λ_ Z).hom)).trans ?_
    rw [← id_tensorHom, t.norm.tensor_eq hd hd hx hyz]
    exact (mul_le_of_le_one_right bot_le (t.norm_good h')).trans
      (mul_le_of_le_one_left bot_le (t.norm.id_le hd))

/-- The first map embeds the intermediate object in a word and the
second is the contraction. No size is assigned to maps into that object. -/
def Gain (d : ℝ≥0) (i : A ⟶ X) (l : A ⟶ Y) : Prop :=
  ∀ ⦃W⦄, Word W → ∀ a : W ⟶ A, d * t.norm.size (a ≫ l) ≤ t.norm.size (a ≫ i)

namespace Gain
variable {t : WordCoordinates s p v} {d e : ℝ≥0} {i : A ⟶ X} {l : A ⟶ Y}

theorem left (h : t.Gain d i l) (hx : Word X) (hy : Word Y) (hz : Word Z) :
    t.Gain d (Z ◁ i) (Z ◁ l) := by
  intro W hw a
  let b := (tensorLeftHomEquiv W Z (Zᘁ : C) A).symm a
  have eq : tensorLeftHomEquiv W Z (Zᘁ : C) A b = a := Equiv.apply_symm_apply _ _
  have hb := h (s.tensor (s.dual hz) hw) b
  rw [← t.norm_curry hw hz hy, ← t.norm_curry hw hz hx,
    tensorLeftHomEquiv_naturality, tensorLeftHomEquiv_naturality, eq] at hb
  exact hb

theorem right (h : t.Gain d i l) (hx : Word X) (hy : Word Y) (hz : Word Z) :
    t.Gain d (i ▷ Z) (l ▷ Z) := by
  intro W hw a
  obtain ⟨c, hc⟩ := s.cross hz
  have h' := h.left hx hy hz hw (a ≫ (c.β A).inv)
  rw [← t.norm_iso hw (s.tensor hz hy) (s.tensor hy hz) _ (c.β Y) (hc hy).1 (hc hy).2,
    ← t.norm_iso hw (s.tensor hz hx) (s.tensor hx hz) _ (c.β X) (hc hx).1 (hc hx).2,
    Category.assoc, Category.assoc, Category.assoc, Category.assoc, c.naturality, c.naturality,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc] at h'
  exact h'

theorem tensor (h : t.Gain d i l) {j : B ⟶ U} {m : B ⟶ V} (h' : t.Gain e j m)
    (hx : Word X) (hy : Word Y) (hu : Word U) (hv : Word V) :
    t.Gain (d * e) (i ⊗ₘ j) (l ⊗ₘ m) := by
  intro W hw a
  have h₁ := h.right hx hy hu hw (a ≫ A ◁ j)
  have h₂ := h'.left hu hv hy hw (a ≫ l ▷ B)
  rw [Category.assoc, Category.assoc, whisker_exchange] at h₁
  rw [Category.assoc, Category.assoc] at h₂
  rw [tensorHom_def' i, tensorHom_def l, mul_assoc]
  exact (mul_le_mul_right h₂ d).trans h₁

end Gain

/-- The right-associated tensor power of a map with an explicit terminal unit. -/
def repeatMap {E : Type*} [Category* E] [MonoidalCategory E] {A X : E} (i : A ⟶ X) : ∀ n, actionWord A (𝟙_ E) n ⟶ actionWord X (𝟙_ E) n
  | 0 => 𝟙 _
  | n + 1 => i ⊗ₘ repeatMap i n

theorem actionWord_mem (s : WordMoves Word) (hx : Word X) (hy : Word Y) (n : ℕ) :
    Word (actionWord X Y n) := by
  induction n with
  | zero => exact hy
  | succ _ ih => exact s.tensor hx ih

theorem Gain.pow {t : WordCoordinates s p v} {d : ℝ≥0} {i : A ⟶ X} {l : A ⟶ Y}
    (h : t.Gain d i l) (hx : Word X) (hy : Word Y) (n : ℕ) :
    t.Gain (d ^ n) (repeatMap i n) (repeatMap l n) := by
  induction n with
  | zero =>
    intro W hw a
    rw [pow_zero, one_mul]
    exact le_rfl
  | succ n ih =>
    rw [pow_succ']
    exact h.tensor ih hx hy (actionWord_mem s hx s.unit n) (actionWord_mem s hy s.unit n)

open ScalarLift

/-- Under failure of the lift, every test in a larger word with an
arbitrary word on either side gains the full exponential factor. -/
theorem Gain.contractions {t : WordCoordinates s p v} {d : ℝ≥0} {P : C} {q : P ⟶ B}
    (h : t.Gain d (embed q) (ScalarLift.scalar q)) (hp : Word P) (hu : Word U) (hv : Word V)
    (n : ℕ) : t.Gain (d ^ n) (U ◁ (repeatMap (embed q) n ▷ V))
      (U ◁ (repeatMap (ScalarLift.scalar q) n ▷ V)) := by
  have hx := s.tensor hp (s.dual hp)
  have he := actionWord_mem s hx s.unit n
  have hl := actionWord_mem s s.unit s.unit n
  exact Gain.left (Gain.right (h.pow hx s.unit n) he hl hv) (s.tensor he hv) (s.tensor hl hv) hu

theorem scalarLifts_iff_no_gain :
    t.norm.HasScalarLifts B ↔ ∀ {P : C}, Word P → ∀ (q : P ⟶ B), Epi q → ∀ d : ℝ≥0,
      t.Gain d (embed q) (ScalarLift.scalar q) → d ≤ 1 := by
  rw [t.norm.scalarLifts_iff]
  constructor
  · intro h P hp q hq d hd
    by_contra! h'
    obtain ⟨Y, hy, u, hu⟩ := h hp q hq d h'
    exact hu.not_ge (hd hy u)
  · intro h P hp q hq d hd
    by_contra! h'
    exact hd.not_ge (h hp q hq d (fun ⦃W⦄ hw a ↦ h' W hw a))

end WordCoordinates
end CatLib.Frobenius
