/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 08:09:25 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.TorsionSyzygy

/-! # A quotient detecting the infinitesimal difference

Use the augmentation action on the integers and on their order-two
quotient. The map out of the syzygy detects the difference between
the left and right copies of the square-zero generator.
-/

@[expose] public section
noncomputable section
namespace CatLib.Enveloping.SquareZero
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open scoped TensorProduct ModuleCat.Algebra
open TrivSqZeroExt

abbrev inflated : ModuleCat.{0} ℤ ⥤ ModuleCat.{0} R :=
  ModuleCat.restrictScalars aug.toRingHom

abbrev integers := inflated.obj (ModuleCat.of ℤ ℤ)
abbrev residue := inflated.obj (ModuleCat.of ℤ (ZMod 2))

def reduction : integers ⟶ residue :=
  inflated.map (ModuleCat.ofHom (X := ModuleCat.of ℤ ℤ) (Y := ModuleCat.of ℤ (ZMod 2))
    (Int.castRingHom (ZMod 2)).toIntAlgHom.toLinearMap)

def quotient : ShortComplex (ModuleCat R) where
  X₁ := integers
  X₂ := integers
  X₃ := residue
  f := (2 : ℤ) • 𝟙 integers
  g := reduction
  zero := by
    ext n
    change (((2 : ℤ) • (show ℤ from n) : ℤ) : ZMod 2) = 0
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr
    exact ⟨n, by simp⟩

theorem quotient_exact : quotient.ShortExact := by
  apply ModuleCat.shortComplex_shortExact
  · intro n
    change ((show ℤ from n) : ZMod 2) = 0 ↔ ∃ m : ℤ, (2 : ℤ) • m = (show ℤ from n)
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨fun ⟨m, h⟩ => ⟨m, by rw [zsmul_eq_mul, h]; rfl⟩,
      fun ⟨m, h⟩ => ⟨m, by rw [← h, zsmul_eq_mul]; rfl⟩⟩
  · intro a b h
    change (2 : ℤ) • (show ℤ from a) = (2 : ℤ) • (show ℤ from b) at h
    rw [zsmul_eq_mul, zsmul_eq_mul] at h
    change (show ℤ from a) = (show ℤ from b)
    exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) h
  · exact (ZMod.intCast_surjective (n := 2))

theorem torsion_free : Mono ((2 : ℤ) • 𝟙 integers) := quotient_exact.mono_f

def detect : syzygy ⟶ residue :=
  ModuleCat.ofHom (X := syzygy) (Y := residue)
    { toFun y := (part y.val).snd
      map_add' := by
        intro y z
        change (part (y.val + z.val)).snd = (part y.val).snd + (part z.val).snd
        rw [map_add, snd_add]
      map_smul' r y := part_mul r y.val ((mult_apply _).symm.trans y.property) }

theorem detect_ne_zero : detect ≠ 0 := by
  intro h
  let y : syzygy := ⟨dx, (mult_apply dx).trans product_dx⟩
  have e : (part dx).snd = 0 := congrArg (fun g : syzygy ⟶ residue => g.hom y) h
  rw [part_dx] at e
  exact one_ne_zero e

end CatLib.Enveloping.SquareZero
