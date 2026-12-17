/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 18:11:11 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.SimpleInductionMeasure
public import CatLib.FusionCategory.Indicators.ShortRotationIntegrality
public import CatLib.NumberTheory.FourthTwistPolynomial
public import Mathlib.Algebra.Order.Floor.Ring

/-! # A fourth-indicator bound on low induction

Corollary 4.4 of Dong–Palcoux–Plessis, extended to any positive Galois
embedding of the spherical dimension character.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory CategoryTheory.MonoidalCategory InducedUnit
open scoped Classical
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]

/-- Write `d` for a nonnegative embedding of the simple dimensions.
The low part of induction of a nonunit simple is bounded by the fourth
moment, rounded down using integral real parts of rotation traces. -/
theorem inducedSimple_fourth_bound (p : PivotalStructure C) (hs : p.IsSpherical)
    (σ : ℂ ≃ₐ[ℚ] ℂ) {d : SimpleClass C → ℝ} (val : ∀ j, σ (pivotalDimension ℂ p j.rep)=(d j:ℂ))
    (pos : ∀ j, 0≤d j) (i : SimpleClass C) (nonunit : i≠fusionUnitClass ℂ) :
    let a := Module.finrank ℂ (𝟙_ C ⟶ tensorPowerObject (i.repᘁ : C) 3)
    let s : ℝ := if Nonempty (i.rep ≅ i.repᘁ) then 1 else 0
    32*(∑ b∈inducedUnitSupport (C:=C),
      (restrictionCoeff ℂ (Center.forget C) i b:ℝ)*restrictedDimension d b) ≤
      (∑ j,d j^2)*(7*d i + (⌊(10*d i+71*s+30*a)/9⌋:ℤ)) := by
  intro a s
  let D := ∑ j,d j^2
  have Dpos : 0≤D := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  let r := ribbonCenterOfSpherical ℂ p hs
  let w (b : SimpleClass (Center C)) := (restrictionCoeff ℂ (Center.forget C) i b:ℝ)*restrictedDimension d b
  let z (b : SimpleClass (Center C)) := σ (twistScalar ℂ r b)
  let m (k : ℕ) := ∑ b,w b*(z b^k).re
  let T (n : ℕ) := cyclicRotationLinear ℂ p (i.repᘁ : C) n
  let ν (n : ℕ) := (σ (LinearMap.trace ℂ _ (T n))).re
  have ht := centerBraidingTwist_induced p
  have Dval : σ (∑ j : SimpleClass C,pivotalDimension ℂ p j.rep^2)=(D:ℂ) := by
    simp only [D,map_sum,map_pow,val,Complex.ofReal_sum,Complex.ofReal_pow]
  have moment (n : ℕ) : m (n+1)=D*ν n := by
    have tr : FusionCenter.inductionTwistTrace r i (n+1)=
        (∑ j : SimpleClass C,pivotalDimension ℂ p j.rep^2)*LinearMap.trace ℂ _ (T n) :=
      induction_twist_trace_rotation p hs r ht i.rep n
    rw [show m (n+1)=_ from inducedSimple_real_twist_moment p hs σ val i (n+1),tr,map_mul,Dval]
    simp [ν]
  obtain ⟨nn,circ,total,first,second⟩ := inducedSimple_real_moments p hs σ val pos i nonunit
  have bds := fourth_twist_bounds w z nn circ (inducedUnitSupport (C:=C))
    (fun b hb => by simp [z,inducedUnitSupport_twist p r ht b hb])
  have v1 : m 1=0 := by simpa only [m,pow_one] using first
  let v2 := (σ (secondIndicator p i.rep)).re
  have v2int : ∃ k : ℤ,v2=k := by
    rcases secondIndicator_simple p i.rep with h|h|h
    · exact ⟨0,by simp [v2,h]⟩
    · exact ⟨1,by simp [v2,h]⟩
    · exact ⟨-1,by simp [v2,h]⟩
  have v2le : v2≤s := by
    by_cases dual : Nonempty (i.rep ≅ i.repᘁ)
    · rcases secondIndicator_selfDual p i.rep dual.some with h|h <;> simp [v2,s,dual,h]
    · simp [v2,s,dual,secondIndicator_of_not_selfDual p i.rep dual]
  have bound := finiteOrderTrace_norm_le_finrank (T 2) (by decide : 0<2+1)
    (cyclicRotationLinear_pow ℂ p (Iso.ext (pivotal_unit_component p)) _ 2) σ
  have v3le : ν 2≤a := (Complex.re_le_norm _).trans bound
  obtain ⟨k2,e2⟩ := v2int
  obtain ⟨k3,e3⟩ := cubicTrace_twice_re_integer (T 2)
    (cyclicRotationLinear_pow ℂ p (Iso.ext (pivotal_unit_component p)) _ 2) σ
  obtain ⟨k4,e4⟩ := quarticTrace_re_integer (T 3)
    (cyclicRotationLinear_pow ℂ p (Iso.ext (pivotal_unit_component p)) _ 3) σ
  let J : ℤ := 8*k2+2*k3+k4
  have integral : (J:ℝ)=8*v2+4*ν 2+ν 3 := by
    change 2*ν 2=(k3:ℝ) at e3
    change ν 3=(k4:ℝ) at e4
    simp only [J,Int.cast_add,Int.cast_mul,Int.cast_ofNat,←e2,←e3,←e4]
    ring
  change m 2=D*v2 at second
  change (∑ b,w b)=d i*D at total
  change 32*_≤7*(∑ b,w b)+12*m 1+8*m 2+4*m 3+m 4 ∧ m 2+6*m 3+9*m 4≤10*(∑ b,w b)+6*m 1 at bds
  rw [v1,second,moment 2,moment 3,total] at bds
  change 32*(∑ b∈inducedUnitSupport (C:=C),w b) ≤ D*(7*d i+(⌊(10*d i+71*s+30*a)/9⌋:ℤ))
  by_cases zero : D=0
  · simpa [zero] using bds.1
  have scaled : D*(v2+6*ν 2+9*ν 3)≤D*(10*d i) := by linarith only [bds.2]
  have unscaled := (le_of_mul_le_mul_left scaled (lt_of_le_of_ne Dpos (Ne.symm zero)))
  have floorBound : J≤⌊(10*d i+71*s+30*a)/9⌋ := Int.le_floor.mpr (by rw [integral]; linarith)
  have low : 32*(∑ b∈inducedUnitSupport (C:=C),w b)≤D*(7*d i+J) := by rw [integral]; linarith only [bds.1]
  exact low.trans (mul_le_mul_of_nonneg_left (add_le_add_right (by exact_mod_cast floorBound) _) Dpos)

end CatLib.FusionCenter
