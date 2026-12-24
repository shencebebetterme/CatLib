/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 02:38:06 +08:00
-/
module

public import CatLib.TensorCategory.DavydovYetter.Pullback
public import CatLib.TensorCategory.DavydovYetter.RelativeExt
public import CatLib.CategoryTheory.Homological.Relative.ShiftEquiv
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The long exact sequence of Davydov–Yetter cohomology

FGS Corollary 4.17. All exactness assertions refer to linear maps
between the cohomology modules of the ordinary cochain complexes.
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
variable {i : A ⟶ B} {q : B ⟶ E} (h : AllowableExact (RelativeCenter.forget F) i q)

/-- The connecting homomorphism for an allowable exact sequence. -/
def connect : H A N n →ₗ[k] H E N (n+1) :=
  (e E (n+1)).toLinearMap ∘ₗ h.connect p.adjunction k N n ∘ₗ (e A n).symm.toLinearMap

theorem pullClass_comp (f : A ⟶ B) :
    pullClass k p N n f ∘ₗ (e B n).toLinearMap = (e A n).toLinearMap ∘ₗ pc f n := by
  ext x
  simp only [pullClass, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

theorem connect_comp :
    connect k p N n h ∘ₗ (e A n).toLinearMap =
      (e E (n+1)).toLinearMap ∘ₗ h.connect p.adjunction k N n := by
  ext x
  change (e E (n+1)) (h.connect p.adjunction k N n ((e A n).symm ((e A n) x))) =
    (e E (n+1)) (h.connect p.adjunction k N n x)
  rw [LinearEquiv.symm_apply_apply]

/-- Exactness at all positions, starting at degree zero. -/
theorem long_exact :
    Function.Injective (pullClass k p N 0 q) ∧
    (∀ n, Function.Exact (pullClass k p N n q) (pullClass k p N n i)) ∧
    (∀ n, Function.Exact (pullClass k p N n i) (connect k p N n h)) ∧
    ∀ n, Function.Exact (connect k p N n h) (pullClass k p N (n+1) q) := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := h.long_exact p.adjunction k N
  refine ⟨(e B 0).injective.comp (h₀.comp (e E 0).symm.injective), ?_, ?_, ?_⟩
  · intro j
    exact Function.Exact.of_ladder_linearEquiv_of_exact
      (pullClass_comp k p N j q) (pullClass_comp k p N j i) (h₁ j)
  · intro j
    exact Function.Exact.of_ladder_linearEquiv_of_exact
      (pullClass_comp k p N j i) (connect_comp k p N j h) (h₂ j)
  · intro j
    exact Function.Exact.of_ladder_linearEquiv_of_exact
      (connect_comp k p N j h) (pullClass_comp k p N (j+1) q) (h₃ j)

/-- Dimension shifting with a relatively projective middle term. -/
theorem connect_bijective (r : IsProjectiveRelativeTo (RelativeCenter.forget F) B) (hn : 0 < n) :
    Function.Bijective (connect k p N n h) :=
  (e E (n+1)).bijective.comp
    ((h.connect_bijective p.adjunction k N n r hn).comp (e A n).symm.bijective)

end CatLib.DavydovYetter.Bar
