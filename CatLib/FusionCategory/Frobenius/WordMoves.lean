/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 21:10:37 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BlockBounds
public import CatLib.TensorCategory.Center.EndHalfBraiding
public import CatLib.CategoryTheory.Monoidal.Duality.DualUniqueness
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Regrouping tensor powers of arbitrary morphisms between central words

In §6 of Hexagon 2612.01644v2, an arbitrary map between images of words
need not commute with their central structures. Bend it into a column
first. Only naturality in the second variable is used in this construction.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory FusionCenter
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    {A B D E : C} {Word : C → Prop}

/-- Closure of a class of arrows lifted from the source category.
There is no braiding on the target category in the hypotheses. -/
structure WordMoves (Word : C → Prop) where
  good : ∀ ⦃A B : C⦄, (A ⟶ B) → Prop
  unit : Word (𝟙_ C)
  tensor : ∀ {A B}, Word A → Word B → Word (A ⊗ B)
  dual : ∀ {A}, Word A → Word (Aᘁ : C)
  id : ∀ {A}, Word A → good (𝟙 A)
  comp : ∀ {A B D} {f : A ⟶ B} {g : B ⟶ D}, good f → good g → good (f ≫ g)
  prod : ∀ {A B D E} {f : A ⟶ B} {g : D ⟶ E}, good f → good g → good (f ⊗ₘ g)
  assoc : ∀ {A B D}, Word A → Word B → Word D → good (α_ A B D).hom ∧ good (α_ A B D).inv
  pair : ∀ {A D}, Word A → Word D →
    good (rightDualTensorIso A D).hom ∧ good (rightDualTensorIso A D).inv
  cross : ∀ {A}, Word A → ∃ c : HalfBraiding A, ∀ {B}, Word B →
    good (c.β B).hom ∧ good (c.β B).inv

/-- Tensor of two columns with the source unit constraint inserted. -/
def joinCols (x : 𝟙_ C ⟶ A) (y : 𝟙_ C ⟶ B) : 𝟙_ C ⟶ A ⊗ B :=
  (λ_ (𝟙_ C)).inv ≫ (x ⊗ₘ y)

/-- Turn an arbitrary morphism into a column, using the chosen dual. -/
def bent (f : A ⟶ B) : 𝟙_ C ⟶ B ⊗ (Aᘁ : C) := η_ A (Aᘁ) ≫ f ▷ (Aᘁ : C)

omit [RightRigidCategory C] in
theorem cross_unit_column (c : HalfBraiding A) (y : 𝟙_ C ⟶ B) :
    (ρ_ A).inv ≫ A ◁ y ≫ (c.β B).hom = (λ_ A).inv ≫ y ▷ A := by
  have hu : (c.β (𝟙_ C)).hom = (ρ_ A).hom ≫ (λ_ A).inv := halfBraiding_unit ⟨A,c⟩
  rw [c.naturality, hu, Category.assoc, Iso.inv_hom_id_assoc]

/-- Only the dual of the first source crosses the second bent column. -/
theorem bent_tensor (f : A ⟶ B) (g : D ⟶ E) (c : HalfBraiding (Aᘁ : C)) :
    joinCols (bent f) (bent g) ≫
      (α_ B (Aᘁ : C) (E ⊗ (Dᘁ : C))).hom ≫
      B ◁ (c.β (E ⊗ (Dᘁ : C))).hom ≫
      B ◁ (α_ E (Dᘁ : C) (Aᘁ : C)).hom ≫
      (α_ B E ((Dᘁ : C) ⊗ (Aᘁ : C))).inv =
    bent (f ⊗ₘ g) ≫ (B ⊗ E) ◁ (rightDualTensorIso A D).hom := by
  have cup := rightDualIso_coevaluation (HasRightDual.exact (X := A ⊗ D))
    (ExactPairing.tensor (X₁ := A) (Y₁ := Aᘁ) (X₂ := D) (Y₂ := Dᘁ))
  change η_ (A ⊗ D) _ ≫ (A ⊗ D) ◁ (rightDualTensorIso A D).hom =
    η_ (A ⊗ D) ((Dᘁ : C) ⊗ (Aᘁ : C)) at cup
  conv_rhs => rw [bent, Category.assoc, ← whisker_exchange, ← Category.assoc, cup]
  calc
    _ = bent f ⊗≫ B ◁ ((ρ_ (Aᘁ : C)).inv ≫ (Aᘁ : C) ◁ bent g ≫
        (c.β (E ⊗ (Dᘁ : C))).hom) ⊗≫ 𝟙 _ := by
      rw [joinCols, tensorHom_def]
      monoidal
    _ = η_ A (Aᘁ) ⊗≫ (f ⊗ₘ bent g) ▷ (Aᘁ : C) ⊗≫ 𝟙 _ := by
      rw [cross_unit_column, bent, tensorHom_def]
      monoidal
    _ = _ := by
      rw [bent, ExactPairing.tensor_coevaluation, tensorHom_def', tensorHom_def']
      monoidal

namespace WordMoves
variable (s : WordMoves Word)

/-- The two columns are related by a single reversible lifted map. -/
def Related (x : 𝟙_ C ⟶ A) (y : 𝟙_ C ⟶ B) : Prop :=
  ∃ e : A ≅ B, s.good e.hom ∧ s.good e.inv ∧ x ≫ e.hom = y

variable {s} {x : 𝟙_ C ⟶ A} {y : 𝟙_ C ⟶ B} {z : 𝟙_ C ⟶ D} {w : 𝟙_ C ⟶ E}

theorem Related.symm (h : s.Related x y) : s.Related y x := by
  obtain ⟨e, a, b, rfl⟩ := h
  exact ⟨e.symm, b, a, by simp⟩

theorem Related.trans (h : s.Related x y) (k : s.Related y z) : s.Related x z := by
  obtain ⟨e, a, b, rfl⟩ := h
  obtain ⟨i, d, f, rfl⟩ := k
  exact ⟨e ≪≫ i, s.comp a d, s.comp f b, (Category.assoc _ _ _).symm⟩

theorem Related.join (h : s.Related x y) (k : s.Related z w) :
    s.Related (joinCols x z) (joinCols y w) := by
  obtain ⟨e, a, b, rfl⟩ := h
  obtain ⟨i, d, f, rfl⟩ := k
  refine ⟨tensorIso e i, s.prod a d, s.prod b f, ?_⟩
  simp only [joinCols, tensorIso_hom, Category.assoc, tensorHom_comp_tensorHom]

variable (s)

theorem same (ha : Word A) (x : 𝟙_ C ⟶ A) : s.Related x x :=
  ⟨Iso.refl A, s.id ha, s.id ha, Category.comp_id x⟩

theorem switch (ha : Word A) (hb : Word B) (x : 𝟙_ C ⟶ A) (y : 𝟙_ C ⟶ B) :
    s.Related (joinCols x y) (joinCols y x) := by
  obtain ⟨c,h⟩ := s.cross ha
  refine ⟨c.β B, (h hb).1, (h hb).2, ?_⟩
  calc
    _ = x ≫ (ρ_ A).inv ≫ A ◁ y ≫ (c.β B).hom := by
      unfold joinCols
      rw [tensorHom_def]
      monoidal
    _ = _ := by
      rw [cross_unit_column, joinCols, tensorHom_def']
      monoidal

theorem reassoc (ha : Word A) (hb : Word B) (hd : Word D)
    (x : 𝟙_ C ⟶ A) (y : 𝟙_ C ⟶ B) (z : 𝟙_ C ⟶ D) :
    s.Related (joinCols (joinCols x y) z) (joinCols x (joinCols y z)) := by
  refine ⟨α_ A B D, (s.assoc ha hb hd).1, (s.assoc ha hb hd).2, ?_⟩
  simp only [joinCols, tensorHom_def]
  monoidal

theorem interchange (ha : Word A) (hb : Word B)
    (x : 𝟙_ C ⟶ A) (y : 𝟙_ C ⟶ B) :
    s.Related (joinCols (joinCols x y) (joinCols x y))
      (joinCols (joinCols x x) (joinCols y y)) := by
  have h := (s.reassoc hb ha hb y x y).symm.trans
    (((s.switch hb ha y x).join (s.same hb y)).trans (s.reassoc ha hb hb x y y))
  exact (s.reassoc ha hb (s.tensor ha hb) x y _).trans
    (((s.same ha x).join h).trans (s.reassoc ha ha (s.tensor hb hb) x x _).symm)

theorem join_bent (ha : Word A) (hb : Word B) (hd : Word D) (he : Word E)
    (f : A ⟶ B) (g : D ⟶ E) :
    s.Related (joinCols (bent f) (bent g)) (bent (f ⊗ₘ g)) := by
  obtain ⟨c,hc⟩ := s.cross (s.dual ha)
  have good {U V : C} {u : U ⟶ V} (h : s.good u) : s.good (B ◁ u) := by
    rw [← id_tensorHom]
    exact s.prod (s.id hb) h
  have a := s.assoc hb (s.dual ha) (s.tensor he (s.dual hd))
  have b := hc (s.tensor he (s.dual hd))
  have d := s.assoc he (s.dual hd) (s.dual ha)
  have e := s.assoc hb he (s.tensor (s.dual hd) (s.dual ha))
  have r := s.pair ha hd
  have r' {U V : C} {u : U ⟶ V} (h : s.good u) : s.good ((B ⊗ E) ◁ u) := by
    rw [← id_tensorHom]
    exact s.prod (s.id (s.tensor hb he)) h
  refine ⟨(α_ B (Aᘁ : C) (E ⊗ (Dᘁ : C))) ≪≫ whiskerLeftIso B (c.β _) ≪≫
    whiskerLeftIso B (α_ E (Dᘁ : C) (Aᘁ : C)) ≪≫ (α_ B E _).symm ≪≫
    whiskerLeftIso (B ⊗ E) (rightDualTensorIso A D).symm, ?_, ?_, ?_⟩
  · exact s.comp a.1 (s.comp (good b.1) (s.comp (good d.1) (s.comp e.2 (r' r.2))))
  · exact s.comp (s.comp (s.comp (s.comp (r' r.1) e.1) (good d.2)) (good b.2)) a.2
  · simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom]
    simpa only [Category.assoc, ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id,
      Category.comp_id] using (bent_tensor f g c =≫ (B ⊗ E) ◁ (rightDualTensorIso A D).inv)

include s in
theorem word (hA : Word A) (n : ℕ) : Word (doubleWord A n) := by
  induction n with
  | zero => exact hA
  | succ _ ih => exact s.tensor ih ih

/-- All dyadic tensor powers can be regrouped at the cost of a single
lifted map and its inverse, independently of the exponent. -/
theorem regroup (ha : Word A) (hb : Word B) (hd : Word D) (he : Word E)
    (f : A ⟶ B) (g : D ⟶ E) (n : ℕ) :
    s.Related (bent (doubleMap (f ⊗ₘ g) n))
      (bent (doubleMap f n ⊗ₘ doubleMap g n)) := by
  suffices s.Related (bent (doubleMap (f ⊗ₘ g) n))
      (joinCols (bent (doubleMap f n)) (bent (doubleMap g n))) from
    this.trans (s.join_bent (s.word ha n) (s.word hb n) (s.word hd n) (s.word he n) _ _)
  induction n with
  | zero => exact (s.join_bent ha hb hd he f g).symm
  | succ n ih =>
    have u := s.word (s.tensor ha hd) n
    have v := s.word (s.tensor hb he) n
    have a := s.word ha n
    have b := s.word hb n
    have d := s.word hd n
    have e := s.word he n
    have p := s.join_bent u v u v (doubleMap (f ⊗ₘ g) n) (doubleMap (f ⊗ₘ g) n)
    have q := s.interchange (s.tensor b (s.dual a)) (s.tensor e (s.dual d))
      (bent (doubleMap f n)) (bent (doubleMap g n))
    exact p.symm.trans ((ih.join ih).trans (q.trans
      ((s.join_bent a b a b _ _).join (s.join_bent d e d e _ _))))

end WordMoves
end CatLib.Frobenius
