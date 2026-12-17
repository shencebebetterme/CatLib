/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 22:27:22 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.PolynomialInduction
public import CatLib.FusionCategory.Indicators.RotationTraceBound
public import CatLib.FusionCategory.Indicators.CubicMultiplicity
public import CatLib.NumberTheory.VanishingTwistMoments

/-! # Local induction bounds from vanishing and cubic indicators -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory CategoryTheory.MonoidalCategory
open scoped Classical
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]

/-- Remark 4.2. If the first `m` indicators vanish, each twist sector has
at most the fraction `1/(m+1)` of the dimension of the induced object.
Taking the support of the induced unit gives the low part. -/
theorem induction_sector_of_vanishing (p : PivotalStructure C) (hs : p.IsSpherical)
    (σ : ℂ ≃ₐ[ℚ] ℂ) {d : SimpleClass C → ℝ}
    (dim : ∀ j, σ (pivotalDimension ℂ p j.rep)=(d j:ℂ)) (pos : ∀ j,0≤d j) (V : C) (m : ℕ)
    (vanish : ∀ k : ℕ,k<m → LinearMap.trace ℂ _ (cyclicRotationLinear ℂ p (Vᘁ : C) k)=0)
    (ζ : ℂ) (circ : ‖ζ‖=1) (U : Finset (SimpleClass (Center C)))
    (at_phase : ∀ b∈U,σ (twistScalar ℂ (ribbonCenterOfSpherical ℂ p hs) b)=ζ) :
    (m+1:ℕ)*(∑ b∈U,(Module.finrank ℂ (b.rep ⟶ centralInductionObj ℂ V):ℝ)*restrictedDimension d b) ≤
      (σ (pivotalDimension ℂ p V)).re*(∑ i,d i^2) := by
  let z (b : SimpleClass (Center C)) := σ (twistScalar ℂ (ribbonCenterOfSpherical ℂ p hs) b)
  let w (b : SimpleClass (Center C)) := (Module.finrank ℂ (b.rep ⟶ centralInductionObj ℂ V):ℝ)*restrictedDimension d b
  obtain ⟨nn,unit,total,higher⟩ := induction_twist_measure p hs σ dim pos V
  have off (k : ℕ) (lo : 0<k) (hi : k≤m) : (∑ b,(w b:ℂ)*z b^k)=0 := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero lo.ne'
    exact (higher n).trans (by rw [vanish n (by omega),map_zero,mul_zero])
  exact (TwistMoments.atom_bound_of_vanishing w z nn unit m off U ζ circ at_phase).trans_eq total

/-- Corollary 4.3. Both local short-polynomial bounds hold for the low
induction part of an arbitrary nonunit simple, counting the cubic multiplicity
at the dual output even for a non-self-dual simple. -/
theorem inducedSimple_cubic_bounds (p : PivotalStructure C) (hs : p.IsSpherical)
    (σ : ℂ ≃ₐ[ℚ] ℂ) {d : SimpleClass C → ℝ}
    (dim : ∀ j, σ (pivotalDimension ℂ p j.rep)=(d j:ℂ)) (pos : ∀ j,0≤d j)
    (i : SimpleClass C) (nonunit : i≠fusionUnitClass ℂ) :
    let D := ∑ j,d j^2
    let L := ∑ b∈inducedUnitSupport (C:=C),
      (restrictionCoeff ℂ (Center.forget C) i b:ℝ)*restrictedDimension d b
    let a := (fusionMultiplicity ℂ i.rep i.rep (i.repᘁ : C):ℝ)
    let v2 := (σ (secondIndicator p i.rep)).re
    9*L≤D*(3*d i+2*v2) ∧ 36*L≤D*(10*d i+8+2*a) := by
  intro D L a v2
  let r := ribbonCenterOfSpherical ℂ p hs
  let z (b : SimpleClass (Center C)) := σ (twistScalar ℂ r b)
  let w (b : SimpleClass (Center C)) := (restrictionCoeff ℂ (Center.forget C) i b:ℝ)*restrictedDimension d b
  let m (k : ℕ) := ∑ b,w b*(z b^k).re
  let a1 := ∑ b, if z b=1 then w b else 0
  have nnD : 0≤D := Finset.sum_nonneg fun j _ => sq_nonneg (d j)
  obtain ⟨nn,circ,total,first,second⟩ := inducedSimple_real_moments p hs σ dim pos i nonunit
  have h₁ : m 1=0 := by simpa only [m,pow_one] using first
  change m 2 = D*v2 at second
  change ∑ b,w b=d i*D at total
  have short := short_indicator_atom_bounds w z nn circ
  change 9*a1 ≤ 3*(∑ b,w b)+4*m 1+2*m 2 ∧ 36*a1 ≤ 10*(∑ b,w b)+16*m 1+8*m 2+2*m 3 at short
  rw [total,h₁,second] at short
  have low : L≤a1 := by
    change ∑ b∈inducedUnitSupport (C:=C),w b≤∑ b,if z b=1 then w b else 0
    rw [←Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset_of_nonneg (fun b hb => Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,by simp [z,inducedUnitSupport_twist p r (centerBraidingTwist_induced p) b hb]⟩)
    exact fun b _ _ => nn b
  have two : v2≤1 := by
    rcases secondIndicator_simple p i.rep with h|h|h <;> simp [v2,h]
  let T := cyclicRotationLinear ℂ p (i.repᘁ : C) 2
  have Dval : σ (∑ j : SimpleClass C,pivotalDimension ℂ p j.rep^2)=(D:ℂ) := by
    simp only [D,map_sum,map_pow,dim,Complex.ofReal_sum,Complex.ofReal_pow]
  have h₃ : m 3 = D*(σ (LinearMap.trace ℂ _ T)).re := by
    rw [show m 3=_ from inducedSimple_real_twist_moment p hs σ dim i 3]
    have tr := induction_twist_trace_rotation p hs r (centerBraidingTwist_induced p) i.rep 2
    change inductionTwistTrace r i 3=(∑ j : SimpleClass C,pivotalDimension ℂ p j.rep^2)*LinearMap.trace ℂ _ T at tr
    rw [tr,map_mul,Dval,Complex.re_ofReal_mul]
  have dim₃ := finiteOrderTrace_norm_le_finrank T (by decide : 0<2+1)
    (cyclicRotationLinear_pow ℂ p (Iso.ext (pivotal_unit_component p)) _ 2) σ
  have bound : (σ (LinearMap.trace ℂ _ T)).re≤a :=
    (Complex.re_le_norm _).trans (dim₃.trans_eq (by rw [finrank_triple_eq_dual_coefficient p]))
  have third : m 3 ≤ D*a := h₃.trans_le (mul_le_mul_of_nonneg_left bound nnD)
  constructor
  · linarith only [low,short.1]
  · linarith only [low,short.2,third,mul_le_mul_of_nonneg_left two nnD]

end CatLib.FusionCenter
