/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:02:55 +08:00
-/
module

public import CatLib.TensorCategory.Center.Indecomposable

/-! # The central unit detects decompositions by tensor ideals

A direct summand which is a two-sided tensor ideal has a projector on
the unit. It acts from both sides as the identity on the summand and as
zero on its complement. This gives a central endomorphism of the unit.

See Kong–Zheng, *The center functor is fully faithful*, §3 (R965).
-/

public section
namespace CatLib
open CategoryTheory Category MonoidalCategory Limits MonoidalPreadditive
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 680000
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]

omit [MonoidalCategory C] [MonoidalPreadditive C] in
private theorem split_unit (Y : C) {A B : C} (e : Y ≅ A ⊞ B) :
    ((e.hom ≫ biprod.fst) ≫ biprod.inl ≫ e.inv) +
      ((e.hom ≫ biprod.snd) ≫ biprod.inr ≫ e.inv) = 𝟙 Y := by
  simpa only [Preadditive.add_comp, Preadditive.comp_add, assoc, id_comp, Iso.hom_inv_id] using
    congrArg (fun f => e.hom ≫ f ≫ e.inv) (biprod.total (X := A) (Y := B))

omit [MonoidalPreadditive C] in
private theorem projection_vanish {A X : C} (l : 𝟙_ C ⟶ A) (r : A ⟶ 𝟙_ C)
    (h : IsZero (A ⊗ X)) (g : IsZero (X ⊗ A)) :
    (l ≫ r) ▷ X = 0 ∧ X ◁ (l ≫ r) = 0 := by
  rw [comp_whiskerRight, whiskerLeft_comp, h.eq_of_src (r ▷ X) 0,
    g.eq_of_src (X ◁ r) 0, comp_zero, comp_zero]
  exact ⟨rfl,rfl⟩

private theorem central_on_sum (Z : Center C) (p : Z.1 ⟶ Z.1)
    {A B X : C} (e : X ≅ A ⊞ B)
    (ha : p ▷ A ≫ (Z.2.β A).hom = (Z.2.β A).hom ≫ A ◁ p)
    (hb : p ▷ B ≫ (Z.2.β B).hom = (Z.2.β B).hom ≫ B ◁ p) :
    p ▷ X ≫ (Z.2.β X).hom = (Z.2.β X).hom ≫ X ◁ p := by
  have t (Y : C) (f : Y ⟶ X) (w : p ▷ Y ≫ (Z.2.β Y).hom = (Z.2.β Y).hom ≫ Y ◁ p) :
      Z.1 ◁ f ≫ p ▷ X ≫ (Z.2.β X).hom = Z.1 ◁ f ≫ (Z.2.β X).hom ≫ X ◁ p := by
    rw [← assoc, ← MonoidalCategory.tensorHom_def', MonoidalCategory.tensorHom_def, assoc,
      Z.2.naturality, ← assoc, w, assoc, ← MonoidalCategory.tensorHom_def',
      MonoidalCategory.tensorHom_def, ← assoc (Z.1 ◁ f), Z.2.naturality, assoc]
  have q : Z.1 ◁ ((e.hom ≫ biprod.fst) ≫ biprod.inl ≫ e.inv) +
      Z.1 ◁ ((e.hom ≫ biprod.snd) ≫ biprod.inr ≫ e.inv) = 𝟙 (Z.1 ⊗ X) := by
    rw [← whiskerLeft_add, split_unit X e, whiskerLeft_id]
  apply (cancel_epi (𝟙 (Z.1 ⊗ X))).mp
  rw [← q]
  rw [Preadditive.add_comp, Preadditive.add_comp]
  congr 1
  · rw [whiskerLeft_comp, assoc, assoc, t A _ ha]
  · rw [whiskerLeft_comp, assoc, assoc, t B _ hb]

/-- If the unit of the Drinfeld center is simple, the original category
is nonzero and admits no nontrivial direct sum decomposition. -/
theorem indecomposable_of_simple_central_unit [Abelian (Center C)] [Simple (𝟙_ (Center C))] :
    IsIndecomposableMultitensorCategory C ∧ ¬ IsZero (𝟙_ C) := by
  refine ⟨?_, fun h => Simple.not_isZero (𝟙_ (Center C))
    ((IsZero.iff_id_eq_zero _).mpr (Center.ext _ _ (h.eq_of_src _ _)))⟩
  intro S T hs ht disj split
  obtain ⟨A,B,a,b,⟨e⟩⟩ := split (𝟙_ C)
  let p := (e.hom ≫ biprod.fst) ≫ biprod.inl ≫ e.inv
  let q := (e.hom ≫ biprod.snd) ≫ biprod.inr ≫ e.inv
  have pq : p + q = 𝟙 _ := split_unit _ e
  have t (Y : C) (y : T Y) : p ▷ Y = 0 ∧ Y ◁ p = 0 :=
    projection_vanish _ _ (disj _ (hs.tensor_right A Y a) (ht.tensor_left A Y y))
      (disj _ (hs.tensor_left Y A a) (ht.tensor_right Y A y))
  have s (Y : C) (y : S Y) : p ▷ Y = 𝟙 _ ∧ Y ◁ p = 𝟙 _ := by
    have g : q ▷ Y = 0 ∧ Y ◁ q = 0 :=
      projection_vanish _ _ (disj _ (hs.tensor_left B Y y) (ht.tensor_right B Y b))
        (disj _ (hs.tensor_right Y B y) (ht.tensor_left Y B b))
    constructor
    · simpa only [add_whiskerRight, g.1, add_zero, id_whiskerRight] using
        congrArg (· ▷ Y) pq
    · simpa only [whiskerLeft_add, g.2, add_zero, whiskerLeft_id] using
        congrArg (Y ◁ ·) pq
  let f : 𝟙_ (Center C) ⟶ 𝟙_ (Center C) := ⟨p, fun X => by
    obtain ⟨U,V,u,v,⟨w⟩⟩ := split X
    apply central_on_sum (𝟙_ (Center C)) p w
    · erw [(s U u).1, (s U u).2, id_comp, comp_id]
    · erw [(t V v).1, (t V v).2, zero_comp, comp_zero]⟩
  by_cases h : f = 0
  · left
    have z : p = 0 := congrArg Center.Hom.f h
    intro Y y
    have u := (s Y y).1.symm
    rw [z, zero_whiskerRight] at u
    exact ((IsZero.iff_id_eq_zero _).mpr u).of_iso (λ_ Y).symm
  · right
    let := isIso_of_hom_simple h
    let : IsIso p := inferInstanceAs (IsIso ((Center.forget C).map f))
    intro Y y
    exact (IsZero.of_mono_eq_zero (p ▷ Y) (t Y y).1).of_iso (λ_ Y).symm

end CatLib
