/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 08:10:40 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Fusion

/-! # Hopf operators of a monoidal adjunction -/

@[expose] public section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Functor.OplaxMonoidal
set_option backward.isDefEq.respectTransparency false
universe v u
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
open Functor.LaxMonoidal Functor.Monoidal
variable {D : Type*} [Category* D] [MonoidalCategory D]
  {F : C ⥤ D} {U : D ⥤ C} (a : F ⊣ U) [F.OplaxMonoidal] [U.Monoidal] [a.IsMonoidal]

namespace Adjunction

def left (X : C) (M : D) : F.obj (X ⊗ U.obj M) ⟶ F.obj X ⊗ M :=
  δ F X (U.obj M) ≫ F.obj X ◁ a.counit.app M

def right (M : D) (X : C) : F.obj (U.obj M ⊗ X) ⟶ M ⊗ F.obj X :=
  δ F (U.obj M) X ≫ a.counit.app M ▷ F.obj X

theorem fusion_left (X Y : C) :
    leftFusion a.toMonad X Y = U.map (left a X (F.obj Y)) ≫ δ U (F.obj X) (F.obj Y) := by
  change (U.map (δ F X (U.obj (F.obj Y))) ≫ δ U _ _) ≫ U.obj (F.obj X) ◁
    U.map (a.counit.app (F.obj Y)) = _
  rw [Category.assoc,δ_natural_right,left,U.map_comp,Category.assoc]
  rfl

theorem fusion_right (X Y : C) :
    rightFusion a.toMonad X Y = U.map (right a (F.obj X) Y) ≫ δ U (F.obj X) (F.obj Y) := by
  change (U.map (δ F (U.obj (F.obj X)) Y) ≫ δ U _ _) ≫
    U.map (a.counit.app (F.obj X)) ▷ U.obj (F.obj Y) = _
  rw [Category.assoc,δ_natural_left,right,U.map_comp,Category.assoc]
  rfl

theorem left_at (X : C) (h : ∀ M, IsIso (left a X M)) (Y : C) :
    IsIso (leftFusion a.toMonad X Y) := by
  rw [fusion_left]
  infer_instance

theorem right_at (Y : C) (h : ∀ M, IsIso (right a M Y)) (X : C) :
    IsIso (rightFusion a.toMonad X Y) := by
  rw [fusion_right]
  infer_instance

section Composition
omit [U.Monoidal] [a.IsMonoidal]
variable {E : Type*} [Category* E] [MonoidalCategory E]
  {G : D ⥤ E} {V : E ⥤ D} (b : G ⊣ V) [G.OplaxMonoidal]

theorem left_comp (X : C) (M : E) :
    left (a.comp b) X M = G.map (left a X (V.obj M)) ≫ left b (F.obj X) M := by
  simp only [left,Functor.comp_obj,comp_δ,Category.assoc,Adjunction.comp_counit_app,
    whiskerLeft_comp,Functor.map_comp,δ_natural_right_assoc]

theorem right_comp (M : E) (X : C) :
    right (a.comp b) M X = G.map (right a (V.obj M) X) ≫ right b M (F.obj X) := by
  simp only [right,Functor.comp_obj,comp_δ,Category.assoc,Adjunction.comp_counit_app,
    comp_whiskerRight,Functor.map_comp,δ_natural_left_assoc]

theorem left_iso_comp (h : ∀ X M, IsIso (left a X M)) (k : ∀ X M, IsIso (left b X M))
    (X : C) (M : E) : IsIso (left (a.comp b) X M) := by
  rw [left_comp]
  infer_instance

theorem right_iso_comp (h : ∀ M X, IsIso (right a M X)) (k : ∀ M X, IsIso (right b M X))
    (M : E) (X : C) : IsIso (right (a.comp b) M X) := by
  rw [right_comp]
  infer_instance

end Composition

section Monad
variable (T : Monad C) [IsBimonad T]

theorem free_left (X : C) (M : T.Algebra) : left T.adj X M = leftOperator X M := by
  rw [left,Monad.adj_counit]
  rfl

theorem free_right (M : T.Algebra) (X : C) : right T.adj M X = rightOperator M X := by
  rw [right,Monad.adj_counit]
  rfl

theorem left_iff (X : C) :
    (∀ Y, IsIso (leftFusion T X Y)) ↔ ∀ M, IsIso (left T.adj X M) := by
  simp only [free_left,Bimonad.left_iff]

theorem right_iff (Y : C) :
    (∀ X, IsIso (rightFusion T X Y)) ↔ ∀ M, IsIso (right T.adj M Y) := by
  simp only [free_right,Bimonad.right_iff]

theorem hopf_iff : (LeftFusionInvertible T ∧ RightFusionInvertible T) ↔
    (∀ X M, IsIso (left T.adj X M)) ∧ (∀ M X, IsIso (right T.adj M X)) := by
  simp only [free_left,free_right,leftFusion_iff,rightFusion_iff]

theorem preHopf_iff :
    ((∀ X, IsIso (leftFusion T (𝟙_ C) X)) ∧ (∀ X, IsIso (rightFusion T X (𝟙_ C)))) ↔
    (∀ M, IsIso (left T.adj (𝟙_ C) M)) ∧ (∀ M, IsIso (right T.adj M (𝟙_ C))) :=
  and_congr (left_iff T _) (right_iff T _)

end Monad
end Adjunction
end CatLib.Bimonad
