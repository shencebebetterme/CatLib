/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 01:49:32 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.SyzygyClass
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.LinearAlgebra.Isomorphisms

/-! # Relative extensions as a subspace of ordinary extensions

Equation (16) of Faitg, Gainutdinov and Schweigert, with an image
criterion. The same construction in each degree uses ordinary
extensions of the preceding syzygy.
-/

@[expose] public section
noncomputable section
namespace CatLib.Augmented
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [Abelian C] {P : Augmented C}
open Abelian
universe w
variable {D : Type*} [Category* D] {U : C ⥤ D}
  (k : Type*) [CommRing k] [Linear k C] [HasExt.{w} C]
  (hP : P.Resolves U) (Y : C) (n : ℕ)

namespace Resolves

/-- Push the short exact sequence at stage `n` out along the syzygy map. -/
def pushClass : (P.syzygy (n+1) ⟶ Y) →ₗ[k] Ext.{w} (P.syzygy n) Y 1 :=
  ((hP.shortExact n).extClass.precompOfLinear k Y (add_zero 1)).comp
    (Ext.linearEquiv₀ (R := k)).symm.toLinearMap

theorem pushClass_apply (f : P.syzygy (n+1) ⟶ Y) :
    hP.pushClass k Y n f = (hP.shortExact n).extClass.comp (Ext.mk₀ f) (add_zero 1) := rfl

theorem pushClass_eq_zero (f : P.syzygy (n+1) ⟶ Y) :
    hP.pushClass k Y n f = 0 ↔ P.syzygyClass k Y (n+1) f = 0 := by
  rw [pushClass_apply, syzygyClass_eq_zero]
  constructor
  · intro h
    obtain ⟨x, hx⟩ := Ext.contravariant_sequence_exact₁ (hP.shortExact n) Y
      (Ext.mk₀ f) (add_zero 1) h
    obtain ⟨b, rfl⟩ := (Ext.mk₀_bijective _ _).surjective x
    rw [Ext.mk₀_comp_mk₀] at hx
    exact ⟨b, (Ext.mk₀_bijective _ _).injective hx⟩
  · rintro ⟨b, rfl⟩
    rw [← Ext.mk₀_comp_mk₀]
    exact (hP.shortExact n).extClass_comp_assoc (Ext.mk₀ b)

/-- Send a relative class to an ordinary one-extension of a syzygy. -/
def toExtension : (P.complex k Y).homology (n+1) →ₗ[k] Ext.{w} (P.syzygy n) Y 1 :=
  LinearMap.liftOfSurjective (hP.syzygyClass_surjective k Y (n+1))
    ⟨hP.pushClass k Y n, fun f => (hP.pushClass_eq_zero k Y n f).mpr⟩

theorem toExtension_syzygyClass (f : P.syzygy (n+1) ⟶ Y) :
    hP.toExtension k Y n (P.syzygyClass k Y (n+1) f) = hP.pushClass k Y n f :=
  LinearMap.equivOfSurjective_apply _ _

theorem toExtension_injective : Function.Injective (hP.toExtension k Y n) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨f, rfl⟩ := hP.syzygyClass_surjective k Y _ x
  rwa [toExtension_syzygyClass, pushClass_eq_zero] at hx

theorem mem_range_toExtension (e : Ext.{w} (P.syzygy n) Y 1) :
    e ∈ LinearMap.range (hP.toExtension k Y n) ↔
      (Ext.mk₀ (P.project n)).comp e (zero_add 1) = 0 := by
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨f, rfl⟩ := hP.syzygyClass_surjective k Y _ x
    rw [toExtension_syzygyClass, pushClass_apply]
    exact (hP.shortExact n).comp_extClass_assoc (Ext.mk₀ f) _
  · intro he
    obtain ⟨x, rfl⟩ := Ext.contravariant_sequence_exact₃ (hP.shortExact n) Y e he (add_zero 1)
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).surjective x
    exact ⟨_, hP.toExtension_syzygyClass k Y n f⟩

end Resolves

namespace Resolves

variable [U.PreservesEpimorphisms] [U.PreservesMonomorphisms]

/-- The subspace is exactly the classes of allowable extensions. -/
theorem extClass_mem_range {V : C} {i : Y ⟶ V} {q : V ⟶ P.syzygy n}
    {w : i ≫ q = 0} (h : (ShortComplex.mk i q w).ShortExact) :
    h.extClass ∈ LinearMap.range (hP.toExtension k Y n) ↔ IsSplitEpi (U.map q) := by
  rw [mem_range_toExtension]
  constructor
  · intro hz
    obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₃ _ h (Ext.mk₀ (P.project n))
      (zero_add 1) hz
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).surjective x
    rw [Ext.mk₀_comp_mk₀] at hx
    have hf : f ≫ q = P.project n := (Ext.mk₀_bijective _ _).injective hx
    let := hP.split_project n
    exact IsSplitEpi.mk' ⟨section_ (U.map (P.project n)) ≫ U.map f,
      by rw [assoc, ← U.map_comp, hf, IsSplitEpi.id]⟩
  · intro hq
    obtain ⟨f, hf⟩ := hP.projective n q (P.project n)
    rw [← hf, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_second_deg_zero]
    change (Ext.mk₀ f).comp ((Ext.mk₀ _).comp h.extClass (zero_add 1)) _ = 0
    rw [h.comp_extClass, Ext.comp_zero]

end Resolves

end CatLib.Augmented
