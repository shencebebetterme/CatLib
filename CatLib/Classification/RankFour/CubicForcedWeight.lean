/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 22:19:19 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.CubicAtomBound

/-! # The two induced-unit sectors in the corrected twist bound -/
@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory FusionCenter SelfDualSphericalization IntermediateField
open scoped Classical
set_option backward.isDefEq.respectTransparency false
open scoped CatLib.SelfDualSphericalization.Cover
attribute [local instance] centerRigid
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)] (sd : SelfDualSimples C)
  (e : Fin 4 ≃ SimpleClass C)
variable [Fintype (SimpleClass (Cover sd))] [IsFusionCategory ℂ (Center (Cover sd))]
  [Fintype (SimpleClass (Center (Cover sd)))]

omit [Fintype (SimpleClass C)] in
/-- The unit coefficient is one on the induced-unit sector and minus one
on its disjoint sign translate. -/
theorem cubic_sector_unit_signs (hu : e 0=fusionUnitClass ℂ) (B : SimpleClass (Center (Cover sd)))
    (hb : B∈inducedUnitSupport) :
    let q := tensorSimplePerm (centralSign sd) (centralSign_square sd)
    cubicRestriction sd e B 0=1 ∧ cubicRestriction sd e (q B) 0= -1 := by
  let q := tensorSimplePerm (centralSign sd) (centralSign_square sd)
  let m (b : Bool) (Z : SimpleClass (Center (Cover sd))) := restrictionCoeff ℂ (Center.forget (Cover sd))
    (simpleClasses sd (b,fusionUnitClass ℂ)) Z
  obtain ⟨unit,sign⟩ := cubic_unit_multiplicities sd B
  change m false B=_ at unit
  change m true (q B)=_ at sign
  simp only [hb,ite_true] at unit sign
  have h := unit_sign_restriction_disjoint sd B
  have h' := unit_sign_restriction_disjoint sd (q B)
  change m true B*m false B=0 at h
  change m true (q B)*m false (q B)=0 at h'
  rw [unit,mul_one] at h
  rw [sign,one_mul] at h'
  rw [cubicRestriction,hu]
  change (m false B:ℤ)-m true B=1 ∧ cubicRestriction sd e (q B) 0= -1
  rw [cubicRestriction,hu]
  change (m false B:ℤ)-m true B=1 ∧ (m false (q B):ℤ)-m true (q B)= -1
  simp [unit,h,sign,h']

/-- The corrected trace mass of the induced unit can occur twice in the
atom at one. This uses the actual central sign permutation. -/
theorem cubic_forced_weight_bound {P : Parameters} (F : Parameters.CubicFrame P
    (fun i => positiveLiftDimension sd (e i))) (hu : e 0=fusionUnitClass ℂ)
    (degree : Module.finrank ℚ (adjoin ℚ (Set.range (fun i => positiveLiftDimension sd (e i))))=3) :
    let K := adjoin ℚ (Set.range (fun i => positiveLiftDimension sd (e i)))
    ∃ (σ : Fin 3 ≃ (K →ₐ[ℚ] ℂ)) (τ : Fin 3→(ℂ ≃ₐ[ℚ] ℂ)),
      (∀ i (x : K),τ i x=σ i x) ∧
      2*(∑ B : ↥(inducedUnitSupport (C:=Cover sd)),∑ i,(τ i (cubicCorrectedWeight sd e F B.1)).re)≤9/7 := by
  intro K
  obtain ⟨σ,τ,lift,pos,_,atom⟩ := cubic_actual_atom_bound sd e F hu degree
  let q := tensorSimplePerm (centralSign sd) (centralSign_square sd)
  let U := inducedUnitSupport (C:=Cover sd)
  let w (B : SimpleClass (Center (Cover sd))) := ∑ i,(τ i (cubicCorrectedWeight sd e F B)).re
  let p := coverPivotal sd
  let ht := coverPivotal_spherical sd
  let r := ribbonCenterOfSpherical ℂ p ht
  let z := centerTwistSquare p ht
  have same (B) (hb : B∈U) : w (q B)=w B := by
    obtain ⟨one,neg⟩ := cubic_sector_unit_signs sd e hu B hb
    change cubicRestriction sd e (q B) 0= -1 at neg
    have opp : cubicCentralDimension sd (q B)= -cubicCentralDimension sd B := by
      unfold cubicCentralDimension
      rw [centralSignPerm_dimension,neg_div]
    dsimp only [w]
    rw [cubic_trace_weight_formula sd e F (q B) σ τ lift,cubic_trace_weight_formula sd e F B σ τ lift]
    simp [opp,one,neg,Finset.sum_neg_distrib]
  have tw (B) (hb : B∈U) : z B=1 := by
    change twistScalar ℂ r B^2=1
    rw [inducedUnitSupport_twist p r (centerBraidingTwist_induced p) B hb,one_pow]
  have dis : Disjoint U (U.map q.toEmbedding) := by
    apply Finset.disjoint_left.mpr
    intro B h m
    obtain ⟨Z,hZ,rfl⟩ := Finset.mem_map.mp m
    have a := (cubic_sector_unit_signs sd e hu Z hZ).2
    have b := (cubic_sector_unit_signs sd e hu (q Z) h).1
    change cubicRestriction sd e (q Z) 0= -1 at a
    omega
  let A (B) := if z B=1 then w B else 0
  have first (B) (h : B∈U) : A B=w B := ite_eq_left (tw B h)
  have second (B) (h : B∈U) : A (q B)=w B := by
    rw [show A (q B)=w (q B) from ite_eq_left ((centralSignPerm_twist sd r B).trans (tw B h)),same B h]
  have bound : (∑ B∈U ∪ U.map q.toEmbedding,A B)≤9/7 := by
    apply le_trans _ atom
    apply Finset.sum_le_univ_sum_of_nonneg
    intro B
    dsimp only [A];split <;> first | exact pos B | exact le_rfl
  rw [Finset.sum_union dis,Finset.sum_map] at bound
  simp only [Equiv.coe_toEmbedding] at bound
  rw [Finset.sum_congr rfl first,Finset.sum_congr rfl second,←two_mul] at bound
  refine ⟨σ,τ,lift,?_⟩
  rw [Finset.sum_subtype U (fun _ => Iff.rfl)] at bound
  exact bound

end CatLib.RankFour
