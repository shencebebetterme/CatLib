/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 23:39:55 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionCategory.Center.GaussSums
public import CatLib.FusionCategory.Center.TwistMeasure
public import CatLib.FusionCategory.Dimension.CharacterDNumber

/-! # The first twist moment and a single formal codegree -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory CategoryTheory.MonoidalCategory CatLib CatLib.InducedUnit CharacterProjector
open scoped Classical
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]

/-- A one-dimensional character contributes a twist-one atom of normalized
squared mass equal to the inverse square of its formal codegree. -/
theorem exists_dualCodegree_atom (p : PivotalStructure C) (hs : p.IsSpherical)
    (χ : GrothendieckRing C →+* ℂ) (nz : dualCodegree χ≠0) :
    ∃ b : ↥(inducedUnitSupport (C:=C)), centerWeight p b.1 = (1/dualCodegree χ)^2 := by
  let := FusionCategory.ofExisting ℂ C
  let D := ∑ i : SimpleClass C, pivotalDimension ℂ p i.rep^2
  have nD : D≠0 := sphericalGlobalDimension_ne_zero p hs
  obtain ⟨A,sa,⟨f,nf,_⟩,dim⟩ := primitive_character_constituent p hs χ
    ((starRingEnd ℂ).comp χ) (character_dual_eq_conjugate χ) nz
  let := sa
  let b := SimpleClass.of A
  let e : b.rep ≅ A := SimpleClass.repOfIso A
  let adj := adjointHomLinearEquiv ℂ (inductionAdjunction (C:=C) ℂ).2 A (𝟙_ C)
  have hn : adj.symm f ≠ 0 := by simpa using nf
  have occurs : b∈inducedUnitSupport := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨e.hom ≫ adj.symm f,by simpa using hn⟩).ne'⟩
  refine ⟨⟨b,occurs⟩,?_⟩
  have h := congrArg (TensorCategory.unitEndEquiv (k:=ℂ) (C:=C)).symm
    (pivotalDimension_iso p ((Center.forget C).mapIso e))
  change (pivotalDimension ℂ p b.rep.1/D)^2=_
  change pivotalDimension ℂ p b.rep.1=pivotalDimension ℂ p A.1 at h
  change pivotalDimension ℂ p A.1 = D/dualCodegree χ at dim
  rw [h,dim]
  field_simp

/-- Ostrik's first spherical inequality, bounding the whole atom of twist
one at each conjugate of the global dimension. -/
theorem twistOne_first_moment (p : PivotalStructure C) (hs : p.IsSpherical)
    (σ : ℂ ≃ₐ[ℚ] ℂ) {D : ℝ}
    (global : σ (∑ i : SimpleClass C, pivotalDimension ℂ p i.rep^2)=(D:ℂ)) :
    2*(∑ b : SimpleClass (Center C), if twistScalar ℂ (ribbonCenterOfSpherical ℂ p hs) b=1
      then (σ (centerWeight p b)).re else 0) ≤ 1+1/D := by
  let r := ribbonCenterOfSpherical ℂ p hs
  have ht := centerBraidingTwist_induced p
  let E := ∑ i : SimpleClass C, pivotalDimension ℂ p i.rep^2
  let w (b : SimpleClass (Center C)) := (σ (centerWeight p b)).re
  let z (b : SimpleClass (Center C)) := σ (twistScalar ℂ r b)
  have ⟨total,pos,_⟩ := centerMeasure_properties p hs
  have mass : ∑ i,w i=1 := by
    dsimp [w]; rw [←Complex.re_sum,←map_sum,total,map_one,Complex.one_re]
  have mom : (∑ i,w i*(z i).re)=1/D := by
    have h := FusionCenter.center_gaussSum p hs r ht
    simp_rw [centerDimension_eq_pivotalDimension p r ht] at h
    have h' : ∑ b, centerWeight p b * twistScalar ℂ r b = 1/E := by
      calc
        _ = (∑ b : SimpleClass (Center C), (pivotalDimension ℂ p b.rep.1)^2*twistScalar ℂ r b)/E^2 := by
          rw [Finset.sum_div]
          apply Finset.sum_congr rfl
          intro b _
          change (_/E)^2*_=_
          ring
        _ = _ := by rw [h]; change E/E^2=1/E;field_simp [show E≠0 from sphericalGlobalDimension_ne_zero p hs]
    have transported := congrArg (fun c => (σ c).re) h'
    simp only [map_sum,Complex.re_sum,map_mul,Complex.mul_re,(pos σ _).2,zero_mul,sub_zero,
      map_div₀,map_one,E,global] at transported
    simpa only [one_div,←Complex.ofReal_inv,Complex.ofReal_re] using transported
  have lo (i : SimpleClass (Center C)) : 0≤w i+w i*(z i).re := by
    obtain ⟨k,hk,h⟩ := isOfFinOrder_iff_pow_eq_one.mp
      (twistScalar_isOfFinOrder ℂ r i (Vafa.simpleTwist_isOfFinOrder ℂ r i))
    have norm : ‖z i‖=1 := Complex.norm_eq_one_of_pow_eq_one (by
      simp only [z,←map_pow,h,map_one]) hk.ne'
    have min := (abs_le.mp (Complex.abs_re_le_norm (z i))).1
    rw [norm] at min
    nlinarith only [mul_nonneg (pos σ i).1 (show 0≤1+(z i).re by linarith)]
  have point (i : SimpleClass (Center C)) :
      2*(if twistScalar ℂ r i=1 then w i else 0)≤w i+w i*(z i).re := by
    by_cases h : twistScalar ℂ r i=1
    · simp [z,h,two_mul]
    · simpa only [ite_eq_right h,mul_zero] using lo i
  have bound := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => point i)
  simpa only [Finset.sum_add_distrib,←Finset.mul_sum,mass,mom] using bound

/-- A single formal codegree in any Galois embedding satisfies the
first-moment inequality of Ostrik. Here f and D are the real images of
the codegree and the spherical global dimension under the same embedding. -/
theorem codegree_first_moment (p : PivotalStructure C) (hs : p.IsSpherical)
    (χ : GrothendieckRing C →+* ℂ) (σ : ℂ ≃ₐ[ℚ] ℂ) {f D : ℝ}
    (value : σ (dualCodegree χ)=(f:ℂ)) (nf : f≠0)
    (global : σ (∑ i : SimpleClass C, pivotalDimension ℂ p i.rep^2)=(D:ℂ)) :
    2*(1/f)^2 ≤ 1+1/D := by
  let r := ribbonCenterOfSpherical ℂ p hs
  have ht := centerBraidingTwist_induced p
  let w (b : SimpleClass (Center C)) := (σ (centerWeight p b)).re
  have nz : dualCodegree χ≠0 := by
    rintro h; rw [h,map_zero] at value
    exact nf (by exact_mod_cast value.symm)
  obtain ⟨b,hb⟩ := exists_dualCodegree_atom p hs χ nz
  have wb : w b=(1/f)^2 := by
    change (σ (centerWeight p _)).re=_
    rw [hb,map_pow,map_div₀,map_one,value]
    norm_cast
  let F (i : SimpleClass (Center C)) := if twistScalar ℂ r i=1 then w i else 0
  have pos (i) : 0≤F i := by
    dsimp [F]; split_ifs; exact (centerMeasure_properties p hs).2.1 σ i |>.1; exact le_rfl
  have val : F b.1=(1/f)^2 := by
    dsimp only [F]
    rw [ite_eq_left (inducedUnitSupport_twist p r ht _ b.2),wb]
  have point := Finset.single_le_sum (s:=Finset.univ) (fun i _ => pos i) (Finset.mem_univ b.1)
  have all := twistOne_first_moment p hs σ global
  change 2*(∑ i,F i)≤1+1/D at all
  rw [val] at point
  linarith only [point,all]

/-- Only the two Galois images of the global dimension are needed for the
single-atom bound. The virtual character used in the proof is the Galois
conjugate of the actual pivotal character. -/
theorem conjugate_dimension_first_moment (p : PivotalStructure C) (hs : p.IsSpherical)
    (σ τ : ℂ ≃ₐ[ℚ] ℂ) {d D : ℝ} (nd : d≠0)
    (large : σ (∑ i : SimpleClass C, pivotalDimension ℂ p i.rep^2)=(D:ℂ))
    (small : τ (∑ i : SimpleClass C, pivotalDimension ℂ p i.rep^2)=(d:ℂ)) :
    2*(1/d)^2 ≤ 1+1/D := by
  let φ := τ.trans σ.symm
  let χ := φ.toRingEquiv.toRingHom.comp (pivotalCharacter p)
  have cd : dualCodegree χ=φ (∑ i : SimpleClass C,pivotalDimension ℂ p i.rep^2) := by
    have dual (i : SimpleClass C) : χ (GrothendieckRing.of (i.repᘁ:C))=χ (GrothendieckRing.of i.rep) := by
      apply congrArg φ
      simp only [pivotalCharacter_of]
      exact congrArg (TensorCategory.unitEndEquiv (k:=ℂ) (C:=C)).symm (hs i.rep).symm
    simp only [dualCodegree,dual,sq,map_sum,map_mul]
    simp [χ]
  exact codegree_first_moment p hs χ σ (by rw [cd];simpa [φ] using small) nd large

end CatLib.FusionCenter
