/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:05:27 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CubicalComparison

/-! # Restriction to components with independent choices of basepoints -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.PathGeometry
open CategoryTheory
open scoped Classical unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {x y z w : X}

open Path.Homotopic
variable {G : Type} [Group G]
local notation "Q" => Path.Homotopic.Quotient

open groupCohomology Boundary
variable (T : Transport X G) (A : Rep.{0} ℂ G)

open External

variable (f : C(Y,X))

def precompose : cycles T A →ₗ[ℂ] cycles (T.pull f) A where
  toFun c := ⟨fun x y p => c.val (f x) (f y) (p.map f.continuous),by
    refine ⟨fun x => cycle_refl c (f x),?_⟩
    intro x y z w p q u v h
    exact c.property.2 _ _ _ _ (h.map f)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem precompose_exact (u : X → A) :
    precompose T A f (coboundary T A u) = coboundary (T.pull f) A (u ∘ f) := rfl

theorem precompose_group (b : cocycles₁ A) :
    precompose T A f (fromGroup T A b) = fromGroup (T.pull f) A b := rfl

def classOf := (LinearMap.range (coboundary T A)).mkQ

def pullback : CubicalH1 T A →ₗ[ℂ] CubicalH1 (T.pull f) A :=
  (LinearMap.range (coboundary T A)).liftQ ((classOf (T.pull f) A).comp (precompose T A f))
    (by
      rintro _ ⟨u,rfl⟩
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨u ∘ f,rfl⟩)

def realize : H1 A →ₗ[ℂ] CubicalH1 T A :=
  (H1π A).hom.liftOfSurjective (H1π_onto A)
    ⟨(classOf T A).comp (fromGroup T A),by
      intro b hb
      obtain ⟨v,hv⟩ := (H1π_eq_zero_iff b).mp hb
      apply (Submodule.Quotient.mk_eq_zero _).mpr
      refine ⟨fun _ => v,Subtype.ext ?_⟩
      funext x y p
      exact congrFun hv (T.along p)⟩

theorem realize_apply (b : cocycles₁ A) :
    realize T A (H1π A b) = classOf T A (fromGroup T A b) :=
  LinearMap.equivOfSurjective_apply _ _

theorem pullback_realize (a : H1 A) :
    pullback T A f (realize T A a) = realize (T.pull f) A a := by
  obtain ⟨b,rfl⟩ := H1π_onto A a
  rw [realize_apply,realize_apply]
  rfl

theorem comparison_realize [PathConnectedSpace X] (x : X) (a : H1 A) :
    comparison T A x (realize T A a) = restrictH1 A (T.loops x) a := by
  obtain ⟨b,rfl⟩ := H1π_onto A a
  rw [realize_apply,restrictH1_apply]
  change H1π _ (loopCocycles T A x (fromGroup T A b)) = _
  rw [loop_fromGroup]

theorem component_restriction [PathConnectedSpace Y] (y : Y) (a : H1 A) :
    comparison (T.pull f) A y (pullback T A f (realize T A a)) =
      restrictH1 A ((T.pull f).loops y) a := by
  rw [pullback_realize,comparison_realize]

end CatLib.Frobenius.PathGeometry
