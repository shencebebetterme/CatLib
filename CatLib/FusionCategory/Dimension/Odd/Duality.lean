/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 08:32:03 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.PrimeExponent
public import CatLib.FusionCategory.Center.RestrictionSpectrum
public import CatLib.FusionCategory.Indicators.IndicatorSpherical
public import CatLib.NumberTheory.CyclotomicProjection

/-! # Duality in an integral spherical category of odd dimension -/

@[expose] public section
noncomputable section
namespace CatLib.OddDimension
open CategoryTheory MonoidalCategory FusionCenter Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] centerRigid fusionCategory_center FusionCategory.center Abelian.hasFiniteBiproducts
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "L" => SimpleClass (Center C)
local notation "u" => fusionUnitClass (C:=C) ℂ
local notation "v" => fusionUnitClass (C:=Center C) ℂ

/-- Integral spherical dimensions, including their positive sign. -/
structure Data (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)] where
  p : PivotalStructure C
  hs : p.IsSpherical
  d : SimpleClass C → ℕ
  value : ∀ i, pivotalDimension ℂ p i.rep = (d i : ℂ)
  odd : Odd (∑ i, d i ^ 2)

namespace Data
variable (D : Data C)

def mass := ∑ i, D.d i ^ 2

theorem global : ∑ i : I, pivotalDimension ℂ D.p i.rep ^ 2 = (D.mass : ℂ) := by
  simp [D.value,mass]

def size (V : C) := ∑ i : I, Module.finrank ℂ (i.rep ⟶ V) * D.d i

theorem object_dim (V : C) : pivotalDimension ℂ D.p V = (D.size V : ℂ) := by
  rw [pivotalDimension_sum_simples]
  simp [size,D.value]

local notation "R" => ribbonCenterOfSpherical ℂ D.p D.hs

theorem center_dim (i : L) :
    ribbonTrace ℂ (R) i.rep (𝟙 i.rep) = (D.size i.rep.1 : ℂ) :=
  (centerDimension_eq_pivotalDimension D.p (R) (centerBraidingTwist_induced D.p) i.rep).trans
    (D.object_dim _)

variable [Fintype (SimpleClass (Center C))]

theorem center_mass : ∑ i : L, D.size i.rep.1 ^ 2 = D.mass ^ 2 := by
  have h := center_ribbon_globalDimension_square D.p (R) (centerBraidingTwist_induced D.p)
    (fun i => congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := C)).symm (D.hs i.rep).symm)
  simp only [D.center_dim,D.global] at h
  exact_mod_cast h

def center : Data (Center C) where
  p := (R).toBraidingTwist.toPivotal
  hs := (R).isSpherical
  d i := D.size i.rep.1
  value i := by rw [← ribbonTrace_id_eq_pivotalDimension,D.center_dim]
  odd := by rw [D.center_mass]; exact D.odd.pow

/-- Squaring all twists is a Galois automorphism on the twist field.
The multiplicities and the dimensions of the simple summands are rational. -/
theorem indicator_zero (i : I) (ne : i ≠ u) : secondIndicator D.p i.rep = 0 := by
  have cp : (ribbonTwistLevel (R)).Coprime 2 := by
    apply Nat.coprime_two_right.mpr
    apply Nat.not_even_iff_odd.mp
    intro h
    exact (Nat.not_even_iff_odd.mpr D.odd) (even_iff_two_dvd.mpr
      (Codegree.prime_dvd_dimension D.p D.hs D.global Nat.prime_two (even_iff_two_dvd.mp h)))
  obtain ⟨σ,act⟩ := CyclotomicProjection.power_automorphism (ribbonTwistLevel_pos (R)) cp
  let Z := centralInductionObj ℂ i.rep
  have eq : σ (ribbonTrace ℂ (R) Z ((End.of ((R).θ.hom.app Z)^1).asHom)) =
      ribbonTrace ℂ (R) Z ((End.of ((R).θ.hom.app Z)^2).asHom) := by
    rw [ribbonTrace_twist_pow,ribbonTrace_twist_pow,map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [D.center_dim,pow_one,map_mul,map_mul,map_natCast,map_natCast,act _
      ((ribbonTwistLevel_dvd_iff (R) _).mp (dvd_refl _) j)]
  have z : ribbonTrace ℂ (R) Z ((End.of ((R).θ.hom.app Z)^1).asHom) = 0 := by
    rw [pow_one]
    let e := (TensorCategory.unitEndEquiv (k:=ℂ) (C:=Center C)).symm
    exact (congrArg e (spherical_induction_firstIndicator D.p D.hs i ne)).trans (map_zero _)
  rw [z,map_zero,spherical_induction_secondIndicator D.p D.hs i.rep] at eq
  exact (mul_eq_zero.mp eq.symm).resolve_left (sphericalGlobalDimension_ne_zero D.p D.hs)

include D in
omit [Fintype (SimpleClass (Center C))] in
theorem nonselfdual (i : I) (ne : i ≠ u) : fusionDualClass ℂ i ≠ i := by
  let := SimpleClass.fintype ℂ (Center C)
  intro h
  let := simple_rightDual ℂ i.rep
  obtain ⟨e⟩ : Nonempty ((i.repᘁ : C) ≅ i.rep) :=
    SimpleClass.of_eq_iff.mp (h.trans (SimpleClass.of_rep _).symm)
  have f := secondIndicator_selfDual D.p i.rep e.symm
  rw [D.indicator_zero i ne] at f
  norm_num at f

end Data
end CatLib.OddDimension
