/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 02:36:56 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Cocycles
public import CatLib.TensorCategory.DavydovYetter.CoefficientMaps
public import CatLib.CategoryTheory.Homological.Relative.Precomp
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Pullback of Davydov–Yetter cochains and classes

Lemma 4.16 of FGS in left-associated coordinates.
-/

@[expose] public section
noncomputable section
namespace CatLib.DavydovYetter.Bar
open CategoryTheory Category Limits MonoidalCategory
open CatLib.DavydovYetter.Multilinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v
variable {C : Type u} {D : Type*} [Category* C] [Category.{v} D] [MonoidalCategory D]
  {F : C ⥤ D}

section

variable {P P' R Q : D}

/-- Whisker on the right by all the letters of the word. -/
def onWord (F : C ⥤ D) : {n : ℕ} → {P P' : D} → (P ⟶ P') → (w : Word C n) →
    (product F n P w ⟶ product F n P' w)
  | 0, _, _, f, _ => f
  | _+1, _, _, f, w => onWord F (f ▷ F.obj w.1) w.2

theorem change_source {n : ℕ} (a : P ⟶ P') (t : Family F n P' R Q) (w : Word C n) :
    change a (𝟙 R) t w = onWord F a w ≫ t w := by
  induction n generalizing P P' R with
  | zero =>
    simp only [change, id_whiskerRight, onWord]
    exact congrArg (fun b : P' ⟶ R ⊗ Q => a ≫ b) (comp_id (t w))
  | succ n ih =>
    simp only [change, id_whiskerRight, onWord]
    exact ih (a ▷ F.obj w.1) (atHead t w.1) w.2

end

variable (k : Type*) [CommRing k] [MonoidalCategory C] [F.Monoidal]
  [Abelian D] [MonoidalPreadditive D] [Linear k D] [MonoidalLinear k D]
  [LeftRigidCategory C] [RigidCategory D]
  (p : HopfDouble.Relative F) {A B E : RelativeCenter F} (N : RelativeCenter F)

local notation "G" => comonad p
local notation "R" => CatLib.Bar.augmented (Comonad.ε (comonad p))

variable (n : ℕ)
local notation "H" => fun X Y n => HomologicalComplex.homology (complex k p X Y) n
local notation "L" => CatLib.Bar.resolution (HopfDouble.Relative.adjunction p)
local notation "T" => CatLib.Bar.power (Comonad.toFunctor (comonad p))
local notation "pc" => CatLib.Bar.precompClass (Comonad.ε (comonad p)) k N
local notation "e" => fun X n => cohomologyEquiv k p X N n

variable (f : A ⟶ B)

/-- Pullback of cochains under the comparison with the bar complex. -/
def pull : term k B N n →ₗ[k] term k A N n :=
  (comparison k p n A N).toLinearMap ∘ₗ
    Linear.leftComp k N (((T) (n+1)).map f) ∘ₗ (comparison k p n B N).symm.toLinearMap

theorem pull_comparison (x : source p n B ⟶ N) :
    pull k p N n f (comparison k p n B N x) =
      comparison k p n A N (((T) (n+1)).map f ≫ x) := by
  simp only [pull, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rfl

/-- FGS Lemma 4.16 on every input word, including the empty word. -/
theorem pull_apply (t : term k B N n) (w : Word C n) :
    (pull k p N n f t).val w = onWord F f.f w ≫ t.val w := by
  obtain ⟨x, rfl⟩ := (comparison k p n B N).surjective t
  rw [pull_comparison, comparison_apply, comparison_apply, read_map, change_source]

theorem pull_d (t : term k B N n) :
    d k p A N n (pull k p N n f t) = pull k p N (n+1) f (d k p B N n t) := by
  obtain ⟨x, rfl⟩ := (comparison k p n B N).surjective t
  rw [pull_comparison, d_comparison, d_comparison, pull_comparison]
  exact congrArg (comparison k p (n+1) A N)
    (CatLib.Bar.natural_assoc (G).ε (n+1) f x).symm

def pullCycle (t : cycles k p B N n) : cycles k p A N n :=
  ⟨pull k p N n f t.val, by
    change d k p A N n _ = 0
    rw [pull_d, show d k p B N n t.val = 0 from t.property, map_zero]⟩

def pullClass : H B N n →ₗ[k] H A N n :=
  (e A n).toLinearMap ∘ₗ pc f n ∘ₗ (e B n).symm.toLinearMap

theorem pullClass_apply (t : cycles k p B N n) :
    pullClass k p N n f (classOf k p B N n t) =
      classOf k p A N n (pullCycle k p N n f t) := by
  obtain ⟨x, rfl⟩ := (cyclesEquiv k p B N n).surjective t
  obtain ⟨y, hy⟩ := (cyclesEquiv k p A N n).surjective (pullCycle k p N n f (cyclesEquiv k p B N n x))
  rw [← hy, ← cohomologyEquiv_classOf, ← cohomologyEquiv_classOf]
  simp only [pullClass, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  congr 1
  apply CatLib.Bar.precompClass_apply
  apply (comparison k p n A N).injective
  rw [← pull_comparison]
  have hy' := congrArg Subtype.val hy.symm
  exact hy'

end CatLib.DavydovYetter.Bar
