/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 23:53:32 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.SecondIndicator
public import CatLib.FusionCategory.Center.TwistMeasure
public import CatLib.FusionCategory.Center.InducedUnitCharacters
public import CatLib.NumberTheory.ShortTwistPolynomials
public import CatLib.FusionCategory.Center.GaussSums

/-! # Moments of the induced twist for a single nonunit simple -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory CategoryTheory.MonoidalCategory CatLib InducedUnit
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] centerRigid
section

variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
    [RigidCategory C] [MonoidalPreadditive C] [Fintype (SimpleClass C)]

/-- Dimension of a central simple at a specified embedding of the base
dimension character, expressed through its restriction multiplicities. -/
def restrictedDimension (d : SimpleClass C → ℝ) (b : SimpleClass (Center C)) : ℝ :=
  ∑ j, (restrictionCoeff ℂ (Center.forget C) j b:ℝ)*d j

end

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]

omit [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))] in
theorem restrictedDimension_eq (p : PivotalStructure C) (σ : ℂ ≃ₐ[ℚ] ℂ)
    {d : SimpleClass C → ℝ} (val : ∀ j, σ (pivotalDimension ℂ p j.rep)=(d j:ℂ))
    (b : SimpleClass (Center C)) : σ (pivotalDimension ℂ p b.rep.1)=(restrictedDimension d b:ℂ) := by
  rw [pivotalDimension_sum_simples ℂ p b.rep.1]
  simp [restrictedDimension,restrictionCoeff,val]
  rfl

/-- At any real embedding of the pivotal dimensions, each real twist moment
is the corresponding embedded trace on the induced object. -/
theorem inducedSimple_real_twist_moment (p : PivotalStructure C) (hs : p.IsSpherical)
    (σ : ℂ ≃ₐ[ℚ] ℂ) {d : SimpleClass C → ℝ} (val : ∀ j, σ (pivotalDimension ℂ p j.rep)=(d j:ℂ))
    (i : SimpleClass C) (n : ℕ) :
    let r := ribbonCenterOfSpherical ℂ p hs
    let w (b : SimpleClass (Center C)) := (restrictionCoeff ℂ (Center.forget C) i b:ℝ)*restrictedDimension d b
    let z (b : SimpleClass (Center C)) := σ (twistScalar ℂ r b)
    (∑ b,w b*(z b^n).re)=(σ (FusionCenter.inductionTwistTrace r i n)).re := by
  intro r w z
  let I := (inductionAdjunction (C:=C) ℂ).1
  let u (b : SimpleClass (Center C)) := restrictionCoeff ℂ (Center.forget C) i b
  have ht := centerBraidingTwist_induced p
  have spec' := ribbonTrace_twist_pow ℂ r (I.obj i.rep) n
  have coef (b : SimpleClass (Center C)) : Module.finrank ℂ (b.rep ⟶ I.obj i.rep)=u b :=
    adjoint_multiplicity ℂ (inductionAdjunction (C:=C) ℂ).2 i b
  change FusionCenter.inductionTwistTrace r i n = _ at spec'
  simp_rw [coef,centerDimension_eq_pivotalDimension p r ht] at spec'
  rw [spec',map_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp only [map_mul,map_natCast,map_pow,restrictedDimension_eq p σ val,w,z]
  rw [mul_comm _ (restrictedDimension d b:ℂ),←mul_assoc]
  simp [u,mul_comm]

/-- Zeroth, first and second real twist moments at an embedding of the dimension row. -/
theorem inducedSimple_real_moments (p : PivotalStructure C) (hs : p.IsSpherical)
    (σ : ℂ ≃ₐ[ℚ] ℂ) {d : SimpleClass C → ℝ} (val : ∀ j, σ (pivotalDimension ℂ p j.rep)=(d j:ℂ))
    (pos : ∀ j, 0≤d j) (i : SimpleClass C) (unit : i≠fusionUnitClass ℂ) :
    let w (b : SimpleClass (Center C)) := (restrictionCoeff ℂ (Center.forget C) i b:ℝ)*restrictedDimension d b
    let z (b : SimpleClass (Center C)) := σ (twistScalar ℂ (ribbonCenterOfSpherical ℂ p hs) b)
    (∀ b, 0≤w b) ∧ (∀ b, ‖z b‖=1) ∧
    (∑ b,w b)=d i*(∑ j,d j^2) ∧ (∑ b,w b*(z b).re)=0 ∧
    (∑ b,w b*(z b^2).re)=(∑ j,d j^2)*(σ (secondIndicator p i.rep)).re := by
  let r := ribbonCenterOfSpherical ℂ p hs
  have ht : CenterTwistInducedBy p r.toBraidingTwist := centerBraidingTwist_induced p
  let I := (inductionAdjunction (C:=C) ℂ).1
  let u (b : SimpleClass (Center C)) := restrictionCoeff ℂ (Center.forget C) i b
  let w (b : SimpleClass (Center C)) : ℝ := (u b:ℝ)*restrictedDimension d b
  let z (b : SimpleClass (Center C)) := σ (twistScalar ℂ r b)
  have nonnegative (b) : 0≤w b := by
    dsimp only [w,restrictedDimension]
    exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (pos j))
  have circ (b) : ‖z b‖=1 := by
    obtain ⟨k,hk,h⟩ := isOfFinOrder_iff_pow_eq_one.mp
      (twistScalar_isOfFinOrder ℂ r b (Vafa.simpleTwist_isOfFinOrder ℂ r b))
    exact Complex.norm_eq_one_of_pow_eq_one (by simp only [z,←map_pow,h,map_one]) hk.ne'
  let t (n : ℕ) := FusionCenter.inductionTwistTrace r i n
  have spec (n : ℕ) : ∑ b,w b*(z b^n).re=(σ (t n)).re :=
    inducedSimple_real_twist_moment p hs σ val i n
  have t1 : t 1=0 := by
    have e := induction_twistTrace_zero_of_hom_zero p hs r ht i.rep (by
      intro f
      by_contra hf
      let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
      have : IsIso f := (isIso_iff_nonzero f).mpr hf
      exact unit (by simpa [fusionUnitClass] using SimpleClass.of_eq_iff.mpr ⟨(asIso f).symm⟩))
    have tr := (congrArg (TensorCategory.unitEndEquiv (k:=ℂ) (C:=Center C)).symm e).trans (map_zero _)
    simp only [t,FusionCenter.inductionTwistTrace,pow_one]
    exact tr
  have t0 : t 0=pivotalDimension ℂ p i.rep * (∑ j : SimpleClass C,pivotalDimension ℂ p j.rep^2) := by
    dsimp only [t,FusionCenter.inductionTwistTrace]
    simp only [pow_zero,End.one_asHom]
    change ribbonTrace ℂ r (I.obj i.rep) (𝟙 (I.obj i.rep))=_
    rw [centerDimension_eq_pivotalDimension p r ht]
    change pivotalDimension ℂ p (inductionEnd i.rep)=_
    rw [inductionEnd,pivotalDimension_biproduct,Finset.mul_sum]
    have hd (j : SimpleClass C) : pivotalDimension ℂ p (j.repᘁ:C)=pivotalDimension ℂ p j.rep :=
      congrArg (TensorCategory.unitEndEquiv (k:=ℂ) (C:=C)).symm (hs j.rep).symm
    simp_rw [pivotalDimension_tensor,hd]
    exact Finset.sum_congr rfl fun j _ => by ring
  have mass : ∑ b,w b=d i*(∑ j,d j^2) := by
    have eq := spec 0
    simp only [pow_zero,Complex.one_re,mul_one,t0,map_mul,map_sum,map_pow,val] at eq
    simpa only [←Complex.ofReal_pow,←Complex.ofReal_sum,←Complex.ofReal_mul,Complex.ofReal_re] using eq
  refine ⟨nonnegative,circ,mass,?_,?_⟩
  · simpa only [pow_one,t1,map_zero,Complex.zero_re] using spec 1
  · have tr : t 2=(∑ j : SimpleClass C,pivotalDimension ℂ p j.rep^2)*secondIndicator p i.rep :=
      induction_twistSquare_trace p hs r ht i.rep
    have eq := spec 2
    simp only [tr,map_mul,map_sum,map_pow,val,←Complex.ofReal_pow,←Complex.ofReal_sum,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at eq
    exact eq

/-- The first induction trace vanishes on every nonunit simple. At a
nonnegative embedding the dimension forced at twist one is at most half
the induced dimension, as in DPP (3.7). -/
theorem inducedUnit_half_mass (p : PivotalStructure C) (hs : p.IsSpherical)
    (σ : ℂ ≃ₐ[ℚ] ℂ) {d : SimpleClass C → ℝ} (val : ∀ j, σ (pivotalDimension ℂ p j.rep)=(d j:ℂ))
    (pos : ∀ j, 0≤d j) (i : SimpleClass C) (unit : i≠fusionUnitClass ℂ) :
    2*(∑ b∈inducedUnitSupport (C:=C), (restrictionCoeff ℂ (Center.forget C) i b:ℝ)*restrictedDimension d b)
      ≤ d i*(∑ j,d j^2) := by
  let r := ribbonCenterOfSpherical ℂ p hs
  let w (b : SimpleClass (Center C)) := (restrictionCoeff ℂ (Center.forget C) i b:ℝ)*restrictedDimension d b
  let z (b : SimpleClass (Center C)) := σ (twistScalar ℂ r b)
  obtain ⟨nn,circ,tot,one,_⟩ := inducedSimple_real_moments p hs σ val pos i unit
  change ∑ b,w b=d i*(∑ j,d j^2) at tot
  change ∑ b,w b*(z b).re=0 at one
  have lower (b) : 0≤w b+w b*(z b).re := by
    have le := (abs_le.mp (Complex.abs_re_le_norm (z b))).1
    rw [circ b] at le
    nlinarith only [mul_nonneg (nn b) (by linarith only [le] : 0≤1+(z b).re)]
  change 2*(∑ b∈inducedUnitSupport (C:=C), w b)≤_
  calc
    _ = ∑ b∈inducedUnitSupport (C:=C), (w b+w b*(z b).re) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b hb
      simp [z,inducedUnitSupport_twist p r (centerBraidingTwist_induced p) b hb,two_mul]
    _ ≤ ∑ b, (w b+w b*(z b).re) := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun b _ _ => lower b)
    _ = _ := by rw [Finset.sum_add_distrib,tot,one,add_zero]

end CatLib.FusionCenter
