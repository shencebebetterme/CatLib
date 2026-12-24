/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 03:40:52 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.ExtOne
public import CatLib.CategoryTheory.Homological.Bar.DegreeZero

/-! # The comparison from relative to ordinary Ext

The map pushes the initial segment of the augmented resolution out
along the morphism from its last syzygy. This defines the comparison
with derived-category Ext even for nonprojective terms.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Abelian
universe w
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] {U : C ⥤ D}
  {P : Augmented C} (k : Type*) [CommRing k] [Linear k C] [HasExt.{w} C]
  (r : P.Resolves U) (Y : C) (n : ℕ)
namespace Augmented.Resolves

/-- The first `n` stages spliced into an ordinary extension. -/
def segment : (i : ℕ) → Ext.{w} (P.obj 0) (P.syzygy i) i
  | 0 => Ext.mk₀ (𝟙 _)
  | i+1 => (segment i).comp (r.shortExact i).extClass rfl

/-- Push the segment out along a morphism. -/
def pushSegment : (P.syzygy n ⟶ Y) →ₗ[k] Ext.{w} (P.obj 0) Y n :=
  ((r.segment n).precompOfLinear k Y (add_zero n)).comp
    (Ext.linearEquiv₀ (R := k)).symm.toLinearMap

theorem pushSegment_apply (f : P.syzygy n ⟶ Y) :
    r.pushSegment k Y n f = (r.segment n).comp (Ext.mk₀ f) (add_zero n) := rfl

theorem pushSegment_succ (f : P.syzygy (n+1) ⟶ Y) :
    r.pushSegment k Y (n+1) f = (r.segment n).comp (r.pushClass k Y n f) rfl := by
  rw [pushSegment_apply, segment, Ext.comp_assoc_of_third_deg_zero, pushClass_apply]

theorem pushSegment_zero (f : P.syzygy n ⟶ Y) (h : P.syzygyClass k Y n f = 0) :
    r.pushSegment k Y n f = 0 := by
  cases n with
  | zero =>
    have h' : P.zeroClass k Y f = 0 := h
    have e : f = 0 := (zeroClass_bijective k r Y).injective (h'.trans (map_zero _).symm)
    rw [e, map_zero]
  | succ n =>
    rw [pushSegment_succ, (r.pushClass_eq_zero k Y n f).mpr h, Ext.comp_zero]

/-- Forget the splitting condition. -/
def absolute : (P.complex k Y).homology n →ₗ[k] Ext.{w} (P.obj 0) Y n :=
  LinearMap.liftOfSurjective (r.syzygyClass_surjective k Y n)
    ⟨r.pushSegment k Y n, fun f => r.pushSegment_zero k Y n f⟩

theorem absolute_syzygyClass (f : P.syzygy n ⟶ Y) :
    r.absolute k Y n (P.syzygyClass k Y n f) =
      (r.segment n).comp (Ext.mk₀ f) (add_zero n) :=
  LinearMap.equivOfSurjective_apply _ _

theorem absolute_zeroClass (f : P.obj 0 ⟶ Y) :
    r.absolute k Y 0 (P.zeroClass k Y f) = Ext.mk₀ f := by
  change r.absolute k Y 0 (P.syzygyClass k Y 0 f) = _
  rw [absolute_syzygyClass, segment, Ext.mk₀_id_comp]

theorem absolute_succ (x : (P.complex k Y).homology (n+1)) :
    r.absolute k Y (n+1) x = (r.segment n).comp (r.toExtension k Y n x) rfl := by
  obtain ⟨f, rfl⟩ := r.syzygyClass_surjective k Y _ x
  rw [toExtension_syzygyClass, ← pushSegment_succ, pushSegment_apply, absolute_syzygyClass]

end Augmented.Resolves

end CatLib
