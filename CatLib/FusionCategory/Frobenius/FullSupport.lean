/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 22:58:41 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ColorSupport
public import CatLib.FusionCategory.Frobenius.FiberModel
public import CatLib.FusionCategory.Frobenius.EtaleLocalization

/-! # The degree-one isomorphism at full support

This applies the finite fiber argument to the actual invariant ring of
the braid coinvariants, at any closed point outside the vanishing locus
of the full-content ideal. The map at the local ring is obtained using
Nakayama and the perfect pairing on dual multiplicities.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory Limits MonObj BraidCoinvariants
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

namespace BraidCoinvariants.FiberModel
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    {X : C} {m : Ideal (InvariantAlgebra X)} [m.IsMaximal]
    (D : FiberModel X m)

theorem invariant_zero (n : ℕ) (v : 𝟙_ C ⟶ obj X n) :
    v ≫ D.incl n = 0 ↔ DirectSum.of (invariants X) n v ∈ m := by
  rw [← (D.equiv _).injective.eq_iff, D.equiv_comp, LinearEquiv.map_zero,
    ← (unitFiberEquiv X m).injective.eq_iff, LinearEquiv.map_zero]
  unfold toColumnFiber
  rw [TensorProduct.mk_apply, unitFiberEquiv_tmul, evaluation_eq_zero]

theorem localized_of_lagrangian (hi : IsIso D.generator) (ha : IsLagrangianAlgebra ℂ D.A)
    (U : C) [Simple U] :
    Function.Bijective (LocalizedModule.map m.primeCompl (degreeOne X U)) :=
  localized_bijective_of_etale X m D.equiv D.nat D.equiv_unit D.equiv_product ha.1 U
    (D.bijective U) (D.bijective (Uᘁ))

end BraidCoinvariants.FiberModel

namespace FullFiber
open DeligneTensorProduct ColoredBraid
variable {M K : Type 1} [Category.{0} M] [Category.{0} K]
    [FusionCategory ℂ M] [FusionCategory ℂ K] [BraidedCategory K]
    [Fintype (SimpleClass M)] (T : DeligneTensorProduct.{0,1} ℂ M M K)
    [T.tensor.obj.Monoidal]

local notation "Q" => (⨁ color ℂ T)

/-- Every closed fiber on the full-support open set is a connected
Lagrangian algebra, and the actual map from Q is an isomorphism. -/
theorem lagrangian (nd : IsMugerNondegenerate K)
    (t : BraidingTwist K) (ht : t.θ.hom.app Q = 𝟙 Q)
    (m : Ideal (InvariantAlgebra Q)) [m.IsMaximal]
    (ha : ¬ fullIdeal (color ℂ T) ≤ m) (D : FiberModel Q m) :
    IsIso D.generator ∧ IsLagrangianAlgebra ℂ D.A := by
  apply iso_of_generators nd t (D.twist t ht) D.connected D.generator (colors_dimension ℂ T)
  intro E q eq mq he
  apply mono_of_colors ℂ T
  have hmul (i j : ℕ) : BraidCoinvariants.mul Q i j ≫ D.incl (i+j) ≫ q =
      ((D.incl i ≫ q) ⊗ₘ (D.incl j ≫ q)) ≫ μ[E.X] := by
    rw [← Category.assoc, D.incl_mul, Category.assoc]
    change _ ≫ μ[D.A] ≫ q = _
    rw [IsMonHom.mul_hom, tensorHom_comp_tensorHom_assoc]
  intro i
  rw [FiberModel.generator, Category.assoc]
  refine survives (color ℂ T) (fun n => D.incl n ≫ q) hmul m ha ?_ i
  intro n v h
  apply (D.invariant_zero n v).mp
  apply injective_invariants ℂ E.X D.connected he.2 q
  change (v ≫ D.incl n) ≫ q = 0 ≫ q
  rw [Category.assoc, h, zero_comp]

/-- The local degree-one comparison on each simple multiplicity module. -/
theorem localized_simple (nd : IsMugerNondegenerate K)
    (t : BraidingTwist K) (ht : t.θ.hom.app Q = 𝟙 Q)
    (m : Ideal (InvariantAlgebra Q)) [m.IsMaximal]
    (ha : ¬ fullIdeal (color ℂ T) ≤ m) (U : K) [Simple U] :
    Function.Bijective (LocalizedModule.map m.primeCompl (degreeOne Q U)) := by
  let D := fiberModel Q m
  obtain ⟨hi, hl⟩ := lagrangian T nd t ht m ha D
  exact D.localized_of_lagrangian hi hl U

end FullFiber
end CatLib.Frobenius
