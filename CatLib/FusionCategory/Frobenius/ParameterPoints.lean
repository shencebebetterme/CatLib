/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 11:28:22 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PolynomialCharts
public import Mathlib.RingTheory.Smooth.Basic

/-! # Evaluation and smoothness of principal charts -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Arrangement

namespace Parameters

open MvPolynomial

variable {J B R : Type} [CommRing B] [CommRing R] {e : B →+* R}
    {x : J → R} {D : Subring R} {b : MvPolynomial J B} (h : Parameters e x D b)

@[instance_reducible] def scalars : Algebra B D :=
  (e.codRestrict D (fun a => h.le (poly_scalar _ _ a))).toAlgebra

theorem constant (a : B) : h.map (C a) = (⟨e a,h.le (poly_scalar _ _ a)⟩ : D) :=
  Subtype.ext (eval₂Hom_C e x a)

def var (i : J) : D := ⟨x i,h.le (poly_coord _ _ i)⟩

theorem variable_map (i : J) : h.map (X i) = h.var i :=
  Subtype.ext (by change eval₂Hom e x (X i) = x i; simp)

theorem smooth [Finite J] : let _ := h.scalars; Algebra.Smooth B D := by
  let _ := h.scalars
  let _ := h.map.toAlgebra
  have := h.localization
  have : IsScalarTower B (MvPolynomial J B) D :=
    IsScalarTower.of_algebraMap_eq (fun a => (h.constant a).symm)
  have : Algebra.Smooth B (MvPolynomial J B) := {}
  have : Algebra.Smooth (MvPolynomial J B) D := Algebra.Smooth.of_isLocalization_Away b
  exact Algebra.Smooth.comp B (MvPolynomial J B) D

theorem frac (d : D) : ∃ n a, d * h.map b ^ n = h.map a := by
  let _ := h.map.toAlgebra
  have := h.localization
  exact IsLocalization.Away.surj b d

theorem unit_map : IsUnit (h.map b) := by
  let _ := h.map.toAlgebra
  have := h.localization
  exact IsLocalization.Away.algebraMap_isUnit (S := D) b

variable {L : Type} [CommRing L] [Algebra B L]

def extend (v : J → L) (u : IsUnit (aeval (R := B) v b)) :
    let _ := h.scalars; D →ₐ[B] L :=
  let _ := h.scalars
  let _ := h.map.toAlgebra
  let _ := h.localization
  let z : D →+* L := IsLocalization.Away.lift b (g := (aeval v).toRingHom) u
  { z with
    commutes' := fun a => by
      change z (algebraMap B D a) = _
      rw [show algebraMap B D a = h.map (C a) from (h.constant a).symm]
      exact (IsLocalization.Away.lift_eq b (S := D) (g := (aeval v).toRingHom) u (C a)).trans
        (aeval_C _ _) }

theorem extend_map (v : J → L) (u : IsUnit (aeval (R := B) v b)) (a) :
    h.extend v u (h.map a) = aeval v a := by
  let _ := h.map.toAlgebra
  have := h.localization
  exact IsLocalization.Away.lift_eq b (S := D) (g := (aeval v).toRingHom) u a

theorem extend_var (v : J → L) (u : IsUnit (aeval (R := B) v b)) (i) :
    h.extend v u (h.var i) = v i := by
  rw [← h.variable_map,h.extend_map,aeval_X]

theorem apply_map (φ : let _ := h.scalars; D →ₐ[B] L) (a) :
    φ (h.map a) = aeval (R := B) (φ ∘ h.var) a := by
  let _ := h.scalars
  induction a using MvPolynomial.induction_on with
  | C c => rw [h.constant,aeval_C]; exact φ.commutes c
  | add p q r s => rw [map_add,map_add,map_add,r,s]
  | mul_X p i r => rw [map_mul,map_mul,map_mul,r,h.variable_map,aeval_X]; rfl

end Parameters

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
