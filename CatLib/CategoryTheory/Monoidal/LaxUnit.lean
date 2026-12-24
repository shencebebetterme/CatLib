/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 15:47:22 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.GentleAction
public import Mathlib.CategoryTheory.Monoidal.Functor

/-! # Saavedra and LR compatibility for lax tensorators

Kock, [*Elementary remarks on units in monoidal categories*](https://arxiv.org/abs/math/0507349),
§6. Neither the tensorator nor the comparison with the unit is assumed invertible.
We first construct associative left and right actions of the image of the unit.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]

/-- A lax multiplicative functor, before choosing the unit map. -/
structure LaxTensorator (F : C ⥤ D) where
  μ (X Y : C) : F.obj X ⊗ F.obj Y ⟶ F.obj (X ⊗ Y)
  natural_left {X Y : C} (f : X ⟶ Y) (Z : C) :
    F.map f ▷ F.obj Z ≫ μ Y Z = μ X Z ≫ F.map (f ▷ Z)
  natural_right {Y Z : C} (X : C) (f : Y ⟶ Z) :
    F.obj X ◁ F.map f ≫ μ X Z = μ X Y ≫ F.map (X ◁ f)
  assoc (X Y Z : C) :
    μ X Y ▷ F.obj Z ≫ μ (X ⊗ Y) Z ≫ F.map (α_ X Y Z).hom =
      (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom ≫ F.obj X ◁ μ Y Z ≫ μ X (Y ⊗ Z)

namespace LaxTensorator

attribute [reassoc] natural_left natural_right assoc

variable {F : C ⥤ D} (p : LaxTensorator F)

/-- Left action on the image of an arbitrary object. -/
def left (X : C) : F.obj (𝟙_ C) ⊗ F.obj X ⟶ F.obj X := p.μ _ _ ≫ F.map (λ_ X).hom

/-- Right action on the image of an arbitrary object. -/
def right (X : C) : F.obj X ⊗ F.obj (𝟙_ C) ⟶ F.obj X := p.μ _ _ ≫ F.map (ρ_ X).hom

/-- Multiplication on the image of the unit. -/
abbrev mul := p.left (𝟙_ C)

theorem right_unit : p.right (𝟙_ C) = p.mul := by
  unfold mul left right
  rw [unitors_equal]

theorem left_assoc (X : C) :
    p.mul ▷ F.obj X ≫ p.left X =
      (α_ (F.obj (𝟙_ C)) (F.obj (𝟙_ C)) (F.obj X)).hom ≫
        F.obj (𝟙_ C) ◁ p.left X ≫ p.left X := by
  unfold mul left
  rw [comp_whiskerRight, Category.assoc, p.natural_left_assoc, whiskerLeft_comp, Category.assoc,
    p.natural_right_assoc, ← p.assoc_assoc]
  simp only [← F.map_comp, triangle_assoc, unitors_equal]

theorem right_assoc (X : C) :
    p.right X ▷ F.obj (𝟙_ C) ≫ p.right X =
      (α_ (F.obj X) (F.obj (𝟙_ C)) (F.obj (𝟙_ C))).hom ≫
        F.obj X ◁ p.mul ≫ p.right X := by
  unfold mul left right
  rw [comp_whiskerRight, Category.assoc, p.natural_left_assoc, whiskerLeft_comp, Category.assoc,
    p.natural_right_assoc, ← p.assoc_assoc]
  simp only [← F.map_comp, triangle_assoc]

theorem mul_assoc :
    p.mul ▷ F.obj (𝟙_ C) ≫ p.mul =
      (α_ (F.obj (𝟙_ C)) (F.obj (𝟙_ C)) (F.obj (𝟙_ C))).hom ≫
        F.obj (𝟙_ C) ◁ p.mul ≫ p.mul := p.left_assoc _

variable (e : 𝟙_ D ⟶ F.obj (𝟙_ C))

/-- The two ordinary unitality equations. -/
structure LR : Prop where
  left (X : C) : e ▷ F.obj X ≫ p.left X = (λ_ (F.obj X)).hom
  right (X : C) : F.obj X ◁ e ≫ p.right X = (ρ_ (F.obj X)).hom

/-- Kock 6.1. The epi conditions are on tensorators at the unit only. -/
structure Saavedra : Prop where
  gentle : GentleUnit p.mul e
  epi_left (X : C) : Epi (p.μ (𝟙_ C) X)
  epi_right (X : C) : Epi (p.μ X (𝟙_ C))

/-- Kock 6.2, necessity, including the epicity of both families. -/
theorem saavedra_of_lr (h : p.LR e) : p.Saavedra e where
  gentle := .of_unit_laws (h.left _) (by rw [← p.right_unit]; exact h.right _)
  epi_left X := (epi_comp_iff_of_isIso _ (F.map (λ_ X).hom)).mp (epi_of_epi_fac (h.left X))
  epi_right X := (epi_comp_iff_of_isIso _ (F.map (ρ_ X).hom)).mp (epi_of_epi_fac (h.right X))

/-- Kock 6.4. The two associative actions are epic, so the unit laws
at the image of the unit extend to all objects. -/
theorem lr_of_saavedra (h : p.Saavedra e) : p.LR e where
  left X := by
    have := h.epi_left X
    have : Epi (p.left X) := by unfold left; infer_instance
    exact GentleUnit.left_of_epi _ (p.left_assoc X) (h.gentle.unit_laws p.mul_assoc).1
  right X := by
    have := h.epi_right X
    have : Epi (p.right X) := by unfold right; infer_instance
    exact GentleUnit.right_of_epi _ (p.right_assoc X) (h.gentle.unit_laws p.mul_assoc).2

/-- Kock 6.2 on a fixed functor and tensorator. -/
theorem lr_iff_saavedra : p.LR e ↔ p.Saavedra e :=
  ⟨p.saavedra_of_lr e, p.lr_of_saavedra e⟩

/-- The monic-action criterion, without assuming either epi condition. -/
theorem lr_of_mono (mul : (e ⊗ₘ e) ≫ p.mul = (λ_ (𝟙_ D)).hom ≫ e)
    (l : ∀ X, Mono (e ▷ F.obj X ≫ p.left X)) (r : ∀ X, Mono (F.obj X ◁ e ≫ p.right X)) :
    p.LR e where
  left X := GentleUnit.left_of_mono _ (p.left_assoc X) mul (l X)
  right X := GentleUnit.right_of_mono _ (p.right_assoc X) mul (r X)

/-- Kock 6.5(b). If every source object is isomorphic to the unit,
epicity at all objects follows from gentleness at the unit. -/
theorem saavedra_of_unit_isos (h : GentleUnit p.mul e) (u : ∀ X, Nonempty (𝟙_ C ≅ X)) :
    p.Saavedra e := by
  obtain ⟨hl, _⟩ := h.unit_laws p.mul_assoc
  have epi : Epi (p.μ (𝟙_ C) (𝟙_ C)) :=
    (epi_comp_iff_of_isIso _ (F.map (λ_ _).hom)).mp (epi_of_epi_fac hl)
  refine ⟨h, fun X => ?_, fun X => ?_⟩
  · obtain ⟨i⟩ := u X
    exact epi_of_epi_fac (p.natural_right _ i.hom)
  · obtain ⟨i⟩ := u X
    exact epi_of_epi_fac (p.natural_left i.hom _)

/-- Construct Mathlib's lax monoidal structure with the given maps. -/
@[instance_reducible] def laxMonoidal (h : p.LR e) : F.LaxMonoidal where
  ε := e
  μ := p.μ
  μ_natural_left := p.natural_left
  μ_natural_right := p.natural_right
  associativity := p.assoc
  left_unitality X := (h.left X).symm
  right_unitality X := (h.right X).symm

end LaxTensorator

/-- The Saavedra description of lax monoidal structures on a functor. -/
structure SaavedraLaxMonoidal (F : C ⥤ D) extends LaxTensorator F where
  ε : 𝟙_ D ⟶ F.obj (𝟙_ C)
  unit : toLaxTensorator.Saavedra ε

/-- Kock 6.2, preserving both the tensorator and the unit map. -/
def saavedraLaxEquiv (F : C ⥤ D) : SaavedraLaxMonoidal F ≃ F.LaxMonoidal where
  toFun s := s.laxMonoidal s.ε (s.lr_of_saavedra s.ε s.unit)
  invFun l :=
    let p : LaxTensorator F := ⟨l.μ, l.μ_natural_left, l.μ_natural_right, l.associativity⟩
    ⟨p, l.ε, p.saavedra_of_lr l.ε
      ⟨fun X => (l.left_unitality X).symm, fun X => (l.right_unitality X).symm⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

end CatLib
