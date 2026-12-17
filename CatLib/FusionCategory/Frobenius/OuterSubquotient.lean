/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 21:33:50 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RepeatedProjection

/-! # Contraction through the outer subquotients of §7

The last paragraph of Lemma 7.1 compares the induced norms on the
two endpoints. A lift at the quotient norm need not land in the
required middle subobject. Project once, keeping the same two outer
subquotients, before using the tensor contraction estimate.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory
open scoped NNReal
set_option backward.isDefEq.respectTransparency false

/-- The two outer subquotients of words in the proof of Lemma 7.1.
Only their presentations are needed in the estimate. -/
structure Outer {C : Type*} [Category* C] (Word : C → Prop) where
  U : C
  V : C
  hu : Word U
  hv : Word V
  S : C
  T : C
  L : C
  R : C
  u : S ⟶ U
  v : T ⟶ V
  a : S ⟶ L
  b : T ⟶ R

namespace Outer
section Tensor
variable {C : Type*} [Category* C] [MonoidalCategory C] {Word : C → Prop}
    (o : Outer Word) {X Y Z : C}

def incl (X : C) : o.S ⊗ (X ⊗ o.T) ⟶ o.U ⊗ (X ⊗ o.V) :=
  o.u ⊗ₘ (𝟙 X ⊗ₘ o.v)

def quot (X : C) : o.S ⊗ (X ⊗ o.T) ⟶ o.L ⊗ (X ⊗ o.R) :=
  o.a ⊗ₘ (𝟙 X ⊗ₘ o.b)

theorem interchange {S T U V : C} (u : S ⟶ U) (v : T ⟶ V) (f : X ⟶ Y) :
    S ◁ (f ▷ T) ≫ (u ⊗ₘ (𝟙 Y ⊗ₘ v)) = (u ⊗ₘ (𝟙 X ⊗ₘ v)) ≫ U ◁ (f ▷ V) := by
  rw [whiskerLeft_comp_tensorHom, tensorHom_comp_whiskerLeft, whiskerRight_comp_tensorHom,
    tensorHom_comp_whiskerRight, Category.comp_id, Category.id_comp]

@[reassoc]
theorem incl_naturality (f : X ⟶ Y) :
    o.S ◁ (f ▷ o.T) ≫ o.incl Y = o.incl X ≫ o.U ◁ (f ▷ o.V) :=
  interchange _ _ _

@[reassoc]
theorem quot_naturality (f : X ⟶ Y) :
    o.S ◁ (f ▷ o.T) ≫ o.quot Y = o.quot X ≫ o.L ◁ (f ▷ o.R) :=
  interchange _ _ _

end Tensor
end Outer

namespace WordCoordinates
variable {k : Type*} [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    {p : PivotalStructure C} {Word : C → Prop} {s : WordMoves Word} {v : AbsoluteValue k ℝ≥0}
    {U V X Y Z A G J : C} {t : WordCoordinates s p v}

/-- The first bound says the target norm is at most the size of any
representative. The second uses a representative attaining the source
quotient norm, before projection onto the middle subobject. -/
theorem Gain.subquotient (o : Outer Word)
    {i : A ⟶ X} {l : A ⟶ Y} {d : ℝ≥0}
    (h : t.Gain d (o.U ◁ (i ▷ o.V)) (o.U ◁ (l ▷ o.V)))
    (hx : Word X) (hg : Word G) (u : G ⟶ J) (r : X ⟶ A) (hr : i ≫ r = 𝟙 A)
    (x : J ⟶ o.L ⊗ (Y ⊗ o.R)) (e f : ℝ≥0)
    (target : ∀ z : J ⟶ o.S ⊗ (Y ⊗ o.T), z ≫ o.quot Y = x →
      e ≤ t.norm.size (u ≫ z ≫ o.incl Y))
    (source : ∃ (a : J ⟶ o.L ⊗ (A ⊗ o.R)) (z : J ⟶ o.S ⊗ (X ⊗ o.T)),
      z ≫ o.quot X = a ≫ o.L ◁ (i ▷ o.R) ∧ a ≫ o.L ◁ (l ▷ o.R) = x ∧
      t.norm.size (u ≫ z ≫ o.incl X) ≤ f) :
    d * e ≤ t.norm.size (r ≫ i) * f := by
  obtain ⟨a, z, hz, ha, hn⟩ := source
  let y := z ≫ o.S ◁ (r ▷ o.T)
  have hy : y ≫ o.quot A = a := by
    dsimp only [y]
    rw [Category.assoc, o.quot_naturality, ← Category.assoc, hz,
      Category.assoc, ← whiskerLeft_comp, ← comp_whiskerRight, hr, id_whiskerRight,
      whiskerLeft_id, Category.comp_id]
  have h₀ := target (y ≫ o.S ◁ (l ▷ o.T)) (by
    rw [Category.assoc, o.quot_naturality, ← Category.assoc, hy, ha])
  rw [Category.assoc, o.incl_naturality, ← Category.assoc, ← Category.assoc] at h₀
  have h₁ := h hg (u ≫ y ≫ o.incl A)
  simp only [Category.assoc] at h₀ h₁
  refine (mul_le_mul_right h₀ d).trans (h₁.trans ?_)
  dsimp only [y]
  rw [Category.assoc, o.incl_naturality_assoc, ← whiskerLeft_comp, ← comp_whiskerRight,
    ← Category.assoc, ← Category.assoc, Category.assoc u z]
  have hw := s.tensor o.hu (s.tensor hx o.hv)
  refine (t.norm.comp_le hg hw hw _ _).trans ?_
  rw [← id_tensorHom, ← tensorHom_id, t.norm.tensor_eq o.hu o.hu (s.tensor hx o.hv)
    (s.tensor hx o.hv), t.norm.tensor_eq hx hx o.hv o.hv, mul_comm (t.norm.size (r ≫ i)) f]
  exact mul_le_mul' hn ((mul_le_of_le_one_left bot_le (t.norm.id_le o.hu)).trans
    (mul_le_of_le_one_right bot_le (t.norm.id_le o.hv)))

end WordCoordinates
end CatLib.Frobenius
