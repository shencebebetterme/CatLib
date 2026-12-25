/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 10:49:47 +08:00
-/
module

public import CatLib.Algebra.Cosimplicial.Tangent.Stabilizer
public import Mathlib.LinearAlgebra.Isomorphisms


/-! # The residual linear action on tangent cohomology

A gauge with nontrivial reduction can identify two different additive
classes. The stabilizer of the base cochain is the group of cocycles in
the preceding degree.
-/

@[expose] public section
noncomputable section
namespace CatLib.Cosimplicial.Tangent
open CategoryTheory SimplexCategory Simplicial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {R : Type*} [CommRing R]

variable {E : CosimplicialObject (AlgCat.{u} R)} {m n : ℕ}
  (h : CommutativeTo n E) (t : m ≤ n)

/-- The linear endomorphism of cohomology induced by an undeformed cocycle. -/
def onH (c : Stabilizer h t) : Module.End R (H E (m+1)) :=
  (cls E _).liftOfSurjective (cls_surjective E _)
    ⟨(cls E _).comp (onCycles h t c), fun x e => by
      change cls E _ x = 0 at e
      change cls E _ (onCycles h t c x) = 0
      obtain ⟨z,hz⟩ := (cls_succ E _ x).mp e
      exact (cls_succ E _ _).mpr ⟨adjoint E c.val z, by rw [onCycles_apply, ← hz, adjoint_d]⟩⟩

theorem onH_cls (c : Stabilizer h t) (x : Z E (m+1)) :
    onH h t c (cls E _ x) = cls E _ (onCycles h t c x) := by
  unfold onH
  rw [LinearMap.equivOfSurjective_apply]
  rfl

theorem adjoint_mul {I : SimplexCategory} (a b : (E.obj I)ˣ) (x : E.obj I) :
    adjoint E (a*b) x = adjoint E a (adjoint E b x) := by
  change (a*b).val * x * ((a*b)⁻¹).val = a.val * (b.val * x * (b⁻¹).val) * (a⁻¹).val
  rw [mul_inv_rev, Units.val_mul, Units.val_mul]
  simp only [mul_assoc]

/-- The action on the additive cohomology object. -/
def residual : Stabilizer h t →* Module.End R (H E (m+1)) where
  toFun := onH h t
  map_one' := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := cls_surjective E _ y
    rw [onH_cls]
    apply congrArg (cls E _)
    apply Subtype.ext
    rw [onCycles_apply, map_one]
    change (1 : E.obj ⦋m+1⦌) * x.val * 1 = x.val
    rw [one_mul, mul_one]
  map_mul' c d := by
    apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := cls_surjective E _ y
    change onH h t _ _ = onH h t c (onH h t d _)
    rw [onH_cls, onH_cls, onH_cls]
    apply congrArg (cls E _)
    apply Subtype.ext
    rw [onCycles_apply, onCycles_apply, onCycles_apply, map_mul]
    exact adjoint_mul _ _ _

theorem residual_cls (c : Stabilizer h t) (x : Z E (m+1)) :
    residual h t c (cls E _ x) = cls E _ (onCycles h t c x) := onH_cls h t c x

/-- A general gauge is a based gauge after the action of its reduction. -/
theorem act_factor (c : Stabilizer h t) (x y : Z E (m+1)) (z : E.obj ⦋m⦌) :
    product (units (extend E)) (evens m) (exp E z * (lift E).app _ c.val) * exp E x.val =
    exp E y.val * product (units (extend E)) (odds m) (exp E z * (lift E).app _ c.val) ↔
    d E m z = y.val - (onCycles h t c x).val := by
  change evenHom (unitBound h) t (_ * _) * _ = _ * oddHom (unitBound h) t (_ * _) ↔ _
  rw [map_mul, map_mul, mul_assoc, even_lift, odd_lift, conjugate E (diagonal h t c),
    ← mul_assoc, ← mul_assoc, mul_left_inj]
  exact gauge_exp E (onCycles h t c x).val y.val z

include h t in
/-- Two deformations with the same chosen reduction are freely gauge equivalent
precisely when their additive classes are in one stabilizer orbit. -/
theorem gauge_iff_orbit (x y : Z E (m+1)) :
    Gauge (units (extend E)) (exp E x.val) (exp E y.val) ↔
      ∃ c : Stabilizer h t, residual h t c (cls E _ x) = cls E _ y := by
  constructor
  · rintro ⟨a,e⟩
    let c : Stabilizer h t := ⟨(reduce E).app _ a, reduces_to_cycle E
      (a := cocycleEquiv E _ x) (b := cocycleEquiv E _ y) e⟩
    obtain ⟨z,hz⟩ := factor E a
    refine ⟨c, ?_⟩
    rw [residual_cls, cls_eq]
    refine ⟨z, (act_factor h t c x y z).mp ?_⟩
    rw [hz] at e
    exact e
  · rintro ⟨c,e⟩
    rw [residual_cls, cls_eq] at e
    obtain ⟨z,hz⟩ := e
    exact ⟨_,(act_factor h t c x y z).mpr hz⟩

end CatLib.Cosimplicial.Tangent
