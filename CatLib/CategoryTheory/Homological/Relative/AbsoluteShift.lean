/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 03:41:09 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.Absolute
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives

/-! # Comparison with ordinary Ext for projective terms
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

/-- Dimension shifting past a projective middle term, for all
positive input degrees. -/
theorem shift_bijective {S : ShortComplex C} (h : S.ShortExact) [Projective S.X₂] :
    Function.Bijective (h.extClass.precompOfLinear k Y (Nat.one_add (n+1))) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨t, rfl⟩ := Ext.contravariant_sequence_exact₁ h Y x (Nat.one_add (n+1)) hx
    rw [Ext.eq_zero_of_projective t, Ext.comp_zero]
  · intro x
    obtain ⟨t, ht⟩ := Ext.contravariant_sequence_exact₃ h Y x
      (Ext.eq_zero_of_projective _) (Nat.one_add (n+1))
    exact ⟨t, ht⟩

theorem absolute_zero_bijective : Function.Bijective (r.absolute k Y 0) := by
  have b := zeroClass_bijective k r Y
  constructor
  · intro x y h
    obtain ⟨x, rfl⟩ := b.surjective x
    obtain ⟨y, rfl⟩ := b.surjective y
    rw [absolute_zeroClass, absolute_zeroClass] at h
    exact congrArg _ ((Ext.mk₀_bijective _ _).injective h)
  · intro e
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).surjective e
    exact ⟨_, r.absolute_zeroClass k Y f⟩

variable (hp : ∀ i, Projective (P.obj (i+1)))
include hp

theorem segment_bijective (m : ℕ) {d : ℕ} (e : n+(m+1) = d) :
    Function.Bijective ((r.segment n).precompOfLinear k Y e) := by
  induction n generalizing m d with
  | zero =>
    have hd : m+1 = d := by omega
    cases hd
    have h : (r.segment 0).precompOfLinear k Y (zero_add (m+1)) =
        (LinearMap.id : Ext.{w} (P.obj 0) Y (m+1) →ₗ[k] _) := by
      ext x
      exact Ext.mk₀_id_comp x
    rw [h]
    exact Function.bijective_id
  | succ n ih =>
    let : Projective (P.stage n).X₂ := hp n
    have b := shift_bijective k Y m (r.shortExact n)
    have d' := ih (m+1) (show n+(m+2) = d by omega)
    convert d'.comp b using 1
    funext t
    exact Ext.comp_assoc (r.segment n) (r.shortExact n).extClass t rfl
      (Nat.one_add (m+1)) e

theorem absolute_bijective : Function.Bijective (r.absolute k Y n) := by
  cases n with
  | zero => exact r.absolute_zero_bijective k Y
  | succ n =>
    have b := r.segment_bijective k Y n hp 0 (rfl : n+1 = _)
    constructor
    · intro x y e
      rw [absolute_succ, absolute_succ] at e
      exact r.toExtension_injective k Y n (b.injective e)
    · intro z
      obtain ⟨t, rfl⟩ := b.surjective z
      have ht : t ∈ LinearMap.range (r.toExtension k Y n) := by
        let := hp n
        rw [mem_range_toExtension]
        exact Ext.eq_zero_of_projective _
      obtain ⟨x, rfl⟩ := ht
      exact ⟨x, r.absolute_succ k Y n x⟩

/-- If the terms are projective, the comparison is a linear equivalence. -/
def absoluteEquiv (hp : ∀ i, Projective (P.obj (i+1))) :
    (P.complex k Y).homology n ≃ₗ[k] Ext.{w} (P.obj 0) Y n :=
  LinearEquiv.ofBijective (r.absolute k Y n) (r.absolute_bijective k Y n hp)

end Augmented.Resolves

end CatLib
