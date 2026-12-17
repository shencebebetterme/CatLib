/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 07:29:11 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.DualAction

/-! # From compatibility with a pairing to algebra laws -/

@[expose] public section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

namespace Compatible
variable {X Y : C} [ExactPairing X Y]
  {F G : C ⥤ C} [F.OplaxMonoidal] [G.OplaxMonoidal]
  {a : F.obj X ⟶ X} {b : F.obj Y ⟶ Y}

theorem identity (X Y : C) [ExactPairing X Y] : Compatible (𝟭 C) (𝟙 X) (𝟙 Y) where
  ev := by simp
  coev := by simp

theorem pre (h : Compatible F a b) (e : G ⟶ F)
    (e₀ : e.app (𝟙_ C) ≫ η F = η G)
    (e₂ : ∀ U V, e.app (U ⊗ V) ≫ δ F U V = δ G U V ≫ (e.app U ⊗ₘ e.app V)) :
    Compatible G (e.app X ≫ a) (e.app Y ≫ b) where
  ev := by
    rw [← e₀,e.naturality_assoc,h.ev,← tensorHom_comp_tensorHom,
      Category.assoc,← Category.assoc (δ G _ _),← e₂]
    simp only [Category.assoc]
  coev := by
    rw [← tensorHom_comp_tensorHom,← Category.assoc (δ G _ _),← e₂,
      Category.assoc,e.naturality_assoc,h.coev,← e₀,Category.assoc]

theorem square (h : Compatible F a b) :
    Compatible (F ⋙ F) (F.map a ≫ a) (F.map b ≫ b) where
  ev := by
    simp only [Functor.comp_map,comp_δ,comp_η,Category.assoc]
    rw [← tensorHom_comp_tensorHom,Category.assoc,δ_natural_assoc,← F.map_comp_assoc,
      h.ev,Functor.map_comp,Functor.map_comp,Category.assoc,Category.assoc,h.ev]
  coev := by
    simp only [Functor.comp_map,comp_δ,comp_η,Category.assoc]
    rw [← tensorHom_comp_tensorHom,δ_natural_assoc,← F.map_comp_assoc,
      ← F.map_comp_assoc,Category.assoc,h.coev,Functor.map_comp,Category.assoc,h.coev]

open IsBimonad
variable {T : Monad C} [IsBimonad T] {r : T.obj X ⟶ X} {s : T.obj Y ⟶ Y}

theorem unit (h : Compatible T.toFunctor r s) :
    Compatible (𝟭 C) (T.η.app X ≫ r) (T.η.app Y ≫ s) :=
  h.pre T.η unit_one (by intro U V; rw [unit_tensor]; simp)

theorem mul (h : Compatible T.toFunctor r s) :
    Compatible (T.toFunctor ⋙ T.toFunctor) (T.μ.app X ≫ r) (T.μ.app Y ≫ s) :=
  h.pre T.μ mul_one (by intro U V; rw [mul_tensor]; simp)

def second (M : T.Algebra) {Y : C} [ExactPairing M.A Y] {s : T.obj Y ⟶ Y}
    (h : Compatible T.toFunctor M.a s) : T.Algebra where
  A := Y
  a := s
  unit := by
    have t := h.unit
    rw [M.unit] at t
    exact t.right_unique (identity _ _)
  assoc := by
    have t := h.mul
    rw [M.assoc] at t
    exact t.right_unique h.square

def first (N : T.Algebra) {X : C} [ExactPairing X N.A] {r : T.obj X ⟶ X}
    (h : Compatible T.toFunctor r N.a) : T.Algebra where
  A := X
  a := r
  unit := by
    have t := h.unit
    rw [N.unit] at t
    exact t.left_unique (identity _ _)
  assoc := by
    have t := h.mul
    rw [N.assoc] at t
    exact t.left_unique h.square

@[instance_reducible]
def lift (M N : T.Algebra) [ExactPairing M.A N.A] (h : Compatible T.toFunctor M.a N.a) :
    ExactPairing M N where
  coevaluation' := ⟨η_ M.A N.A,h.coev⟩
  evaluation' := ⟨ε_ M.A N.A,h.ev.trans (Category.assoc _ _ _).symm⟩
  coevaluation_evaluation' := by
    apply T.forget.map_injective
    change (𝟙 N.A ⊗ₘ η_ M.A N.A) ≫ (α_ _ _ _).inv ≫ (ε_ M.A N.A ⊗ₘ 𝟙 N.A) =
      (ρ_ _).hom ≫ (λ_ _).inv
    simp
  evaluation_coevaluation' := by
    apply T.forget.map_injective
    change (η_ M.A N.A ⊗ₘ 𝟙 M.A) ≫ (α_ _ _ _).hom ≫ (𝟙 M.A ⊗ₘ ε_ M.A N.A) =
      (λ_ _).hom ≫ (ρ_ _).inv
    simp

end Compatible
end CatLib.Bimonad
