/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 08:00:20 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Bar.GroundRetract
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.TensorProduct.Basic

/-! # A relatively projective bimodule which is not projective

GHS Example 2.11 over the commutative ring of integers, with algebra
the ground ring itself. Induce the module of order two from the
ground ring to the actual enveloping algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.ScalarExtension
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open scoped TensorProduct ModuleCat.Algebra


namespace IntegerEnvelope

abbrev R := ℤ ⊗[ℤ] ℤᵐᵒᵖ
abbrev X := ModuleCat.of ℤ (ZMod 2)
abbrev M := (induce ℤ R).obj X

def value : R ≃ₗ[ℤ] ℤ :=
  (TensorProduct.lid ℤ ℤᵐᵒᵖ).trans (MulOpposite.opLinearEquiv ℤ).symm

theorem value_one : value 1 = 1 := by
  rw [Algebra.TensorProduct.one_def, value, LinearEquiv.trans_apply,
    TensorProduct.lid_tmul, one_smul]
  rfl

/-- There is no additive lift of the identity across reduction modulo two. -/
theorem modTwo : ¬ Projective X := by
  intro h
  let q : ModuleCat.of ℤ ℤ ⟶ X :=
    ModuleCat.ofHom (Int.castRingHom (ZMod 2)).toIntAlgHom.toLinearMap
  have : Epi q := (ModuleCat.epi_iff_surjective q).mpr (ZMod.ringHom_surjective _)
  let g : ZMod 2 →ₗ[ℤ] ℤ := (Projective.factorThru (𝟙 X) q).hom
  have z : g 1 + g 1 = 0 := by
    rw [← map_add, show (1 : ZMod 2) + 1 = 0 by decide, map_zero]
  have l : q.hom (g 1) = (1 : ZMod 2) :=
    congrArg (fun b : X ⟶ X => b.hom 1) (Projective.factorThru_comp (𝟙 X) q)
  rw [show g 1 = 0 by omega, map_zero] at l
  exact zero_ne_one l

/-- The assertion about projective objects in Example 2.11 fails without
a ground-ring condition. -/
theorem counterexample :
    IsSplitEpi ((adjunction ℤ R).toComonad.ε.app M) ∧ ¬ Projective M := by
  let : Module.Projective ℤ R := Module.Projective.of_equiv' value.symm
  refine ⟨(IsProjectiveRelativeTo.iff_split_counit (adjunction ℤ R)).mp
    (Bar.projective_free (adjunction ℤ R) X), ?_⟩
  exact fun h => modTwo ((induced_iff ℤ R value.toLinearMap value_one X).mp h)

end IntegerEnvelope

end CatLib.ScalarExtension
