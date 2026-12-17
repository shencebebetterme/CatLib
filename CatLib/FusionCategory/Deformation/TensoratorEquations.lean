/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:01:47 +08:00
-/
module

public import CatLib.FusionCategory.Deformation.FunctorCochains
public import CatLib.CategoryTheory.Semisimple.TensorComparison
public import CatLib.CategoryTheory.Monoidal.TensorCompatibility
public import Mathlib.LinearAlgebra.BilinearMap

/-!
# Polynomial equations and orbits of tensorators

On a fixed functor `F`, the associativity equation is quadratic in `μ`. The
action of an invertible natural transformation `g` is polynomial in `g` and
`g⁻¹`. The first variations of these two expressions are the conventional
Davydov–Yetter differentials `d₂` and `d₁`.
-/

@[expose] public section
noncomputable section

namespace CatLib.DavydovYetter

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.LaxMonoidal.ofBifunctor
set_option backward.isDefEq.respectTransparency false

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    (F : C ⥤ D)

/-- The comparison of a given strong monoidal structure on `F`. -/
def tensorator (m : F.Monoidal) : TwoCochain F :=
  letI := m
  (Functor.curriedTensorPreIsoPost F).hom

/-- The space of actual strong monoidal comparisons on a fixed underlying functor. -/
abbrev TensoratorSpace := Set.range (tensorator F)

/-- Precomposition in each tensor factor independently. -/
def pairAction (a b : End F) : curriedTensorPre F ⟶ curriedTensorPre F where
  app X := {
    app Y := a.asHom.app X ⊗ₘ b.asHom.app Y
    naturality := by simp [← id_tensorHom] }
  naturality := by intros; ext; simp [← tensorHom_id]

variable [Preadditive D] [MonoidalPreadditive D] (k : Type*) [Field k]
    [Linear k D] [MonoidalLinear k D]

/-- Polarize the two composites in the tensorator associativity diagram. -/
def associativityForm : TwoCochain F →ₗ[k] TwoCochain F →ₗ[k] ThreeCochain F :=
  LinearMap.mk₂ k (fun s t =>
    secondMap₁ F ≫ secondMap₂ s ≫ secondMap₃ t - firstMap₁ s ≫ firstMap₂ t ≫ firstMap₃ F)
    (by intros; ext; simp; abel)
    (by intros; ext; simp [smul_sub])
    (by intros; ext; simp; abel)
    (by intros; ext; simp [smul_sub])

/-- The two incoming copies of the gauge act bilinearly. -/
def gaugeInputs (t : TwoCochain F) : End F →ₗ[k] End F →ₗ[k] TwoCochain F :=
  LinearMap.mk₂ k (fun a b => pairAction F a b ≫ t)
    (by intros; ext; simp [pairAction, tensorHom_def])
    (by intros; ext; simp [pairAction, tensorHom_def])
    (by intros; ext; simp [pairAction, tensorHom_def])
    (by intros; ext; simp [pairAction, tensorHom_def])

/-- The outgoing inverse gauge acts by postcomposition on `F(X ⊗ Y)`. -/
def gaugeOutput : End F →ₗ[k] TwoCochain F →ₗ[k] TwoCochain F :=
  LinearMap.mk₂ k (fun a t => t ≫ postDerivative F a.asHom)
    (by intros; ext; simp)
    (by intros; ext; simp)
    (by intros; simp)
    (by intros; simp)

theorem tensorator_quadratic (m : F.Monoidal) :
    associativityForm F k (tensorator F m) (tensorator F m) = 0 := by
  let := m
  ext X Y Z
  change (α_ (F.obj X) (F.obj Y) (F.obj Z)).hom ≫ F.obj X ◁ μ F Y Z ≫ μ F X (Y ⊗ Z) -
    μ F X Y ▷ F.obj Z ≫ μ F (X ⊗ Y) Z ≫ F.map (α_ X Y Z).hom = 0
  rw [Functor.LaxMonoidal.associativity, sub_self]

variable [m : F.Monoidal]

/-- Differentiating the associativity equation at a tensorator gives `d₂`. -/
theorem associativityForm_derivative (t : TwoCochain F) :
    associativityForm F k t (tensorator F m) + associativityForm F k (tensorator F m) t =
      d₂ F k t := by
  ext X Y Z
  simp [associativityForm, tensorator, d₂]
  abel

/-- The tangent to `g ↦ (g ⊗ g) ≫ μ ≫ g⁻¹` at `g = 1` is the coboundary `d₁`. -/
theorem gauge_derivative (a : End F) :
    gaugeOutput F k (-a) (gaugeInputs F k (tensorator F m) 1 1) +
      gaugeOutput F k 1 (gaugeInputs F k (tensorator F m) a 1 +
        gaugeInputs F k (tensorator F m) 1 a) = d₁ F k a.asHom := by
  ext X Y
  simp [gaugeOutput, gaugeInputs, pairAction, tensorator, d₁_app]
  abel

end CatLib.DavydovYetter
