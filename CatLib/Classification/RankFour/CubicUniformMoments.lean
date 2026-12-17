/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 22:09:29 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.CubicCorrectedAverage
public import CatLib.NumberTheory.TwistWeightAverage

/-! # Six corrected cubic moments for the actual squared center twists -/
@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory FusionCenter SelfDualSphericalization IntermediateField
open scoped ComplexConjugate Classical
set_option backward.isDefEq.respectTransparency false
open scoped CatLib.SelfDualSphericalization.Cover
attribute [local instance] centerRigid

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)] (sd : SelfDualSimples C)
  (e : Fin 4 ≃ SimpleClass C)
variable [Fintype (SimpleClass (Cover sd))] [IsFusionCategory ℂ (Center (Cover sd))]
  [Fintype (SimpleClass (Center (Cover sd)))]

omit [IsFusionCategory ℂ (Center (Cover sd))] [Fintype (SimpleClass (Center (Cover sd)))] in
/-- The dimension of every restricted central simple and all its
Galois conjugates are real, also after normalization. -/
theorem cubicCentralDimension_real (τ : ℂ ≃ₐ[ℚ] ℂ) (B : SimpleClass (Center (Cover sd))) :
    conj (τ (cubicCentralDimension sd B))=τ (cubicCentralDimension sd B) := by
  rw [cubicCentralDimension,←cover_dimension_eq_twice sd]
  simp only [map_div₀,map_sum,map_pow,sphericalDimension_galois_real _ (coverPivotal_spherical sd) τ]

omit [IsFusionCategory ℂ (Center (Cover sd))] [Fintype (SimpleClass (Center (Cover sd)))] in
/-- The character correction is totally real as well. -/
theorem cubicCorrectedWeight_real {P : Parameters}
    (F : Parameters.CubicFrame P (fun i => positiveLiftDimension sd (e i)))
    (τ : ℂ ≃ₐ[ℚ] ℂ) (B : SimpleClass (Center (Cover sd))) :
    (τ (cubicCorrectedWeight sd e F B)).im=0 := by
  apply Complex.conj_eq_iff_im.mp
  have d (j : Fin 4) : conj (τ (positiveLiftDimension sd (e j)))=τ (positiveLiftDimension sd (e j)) := by
    have eq : pivotalDimension ℂ (coverPivotal sd) (positive sd (e j))=positiveLiftDimension sd (e j) :=
      coverPivotal_dimension sd _
    rw [←eq]
    exact sphericalDimension_galois_real _ (coverPivotal_spherical sd) _ _
  simp only [cubicCorrectedWeight,Parameters.CubicFrame.correctedRow,map_mul,map_sum,map_intCast,
    map_div₀,map_ofNat,map_add,map_pow,cubicCentralDimension_real,d]

/-- Uniformly powering the actual squared center twists gives simultaneous
real moments one at orders one through six, with the weights given by the
traces of the corrected restriction dimensions. -/
theorem cubic_uniform_moments {P : Parameters} (F : Parameters.CubicFrame P (fun i => positiveLiftDimension sd (e i)))
    (hu : e 0=fusionUnitClass ℂ)
    (degree : Module.finrank ℚ (adjoin ℚ (Set.range (fun i => positiveLiftDimension sd (e i))))=3) :
    ∃ N : ℕ,∃ hn : NeZero N,letI := hn
      let K := adjoin ℚ (Set.range (fun i => positiveLiftDimension sd (e i)))
      let z := centerTwistSquare (coverPivotal sd) (coverPivotal_spherical sd)
      ∃ (σ : Fin 3 ≃ (K →ₐ[ℚ] ℂ)) (τ : Fin 3→(ℂ ≃ₐ[ℚ] ℂ)),
        (∀ i (x : K),τ i x=σ i x) ∧ (∀ B,z B^N=1) ∧
        ∀ k : ℕ,1≤k → k≤6 →
          (∑ B : SimpleClass (Center (Cover sd)),(∑ i,(τ i (cubicCorrectedWeight sd e F B)).re) *
            (∑ u : (ZMod N)ˣ,((z B^(u:ZMod N).val)^k).re))=Fintype.card (ZMod N)ˣ := by
  let K := adjoin ℚ (Set.range (fun i => positiveLiftDimension sd (e i)))
  let z := centerTwistSquare (coverPivotal sd) (coverPivotal_spherical sd)
  obtain ⟨_,_,orders⟩ := centerMeasure_properties (coverPivotal sd) (coverPivotal_spherical sd)
  choose h pos tor using orders
  let N := 3*∏ B,h B
  have hn : 0<N := Nat.mul_pos (by decide) (Finset.prod_pos (fun B _ => pos B))
  let nonzero : NeZero N := ⟨hn.ne'⟩
  have root (B) : z B^N=1 := by
    have dv : h B∣N := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem h (Finset.mem_univ B)) 3
    obtain ⟨m,hm⟩ := dv
    rw [hm,pow_mul,show z B^h B=1 from tor B,one_pow]
  obtain ⟨p,σ,τ,same,lifts,fix⟩ := cubic_twist_averaging_lifts K degree (N:=N) (dvd_mul_right ..)
  refine ⟨N,nonzero,σ,τ,lifts,root,fun k low high => ?_⟩
  apply twistWeightAverage p same τ (cubicCorrectedWeight sd e F) z root
    (fun i B => cubicCorrectedWeight_real sd e F (τ i) B)
  intro u
  exact cubic_corrected_moment sd e F hu σ τ lifts (k*p u) fun i x => by
    have eq : 2*(k*p u)=2*k*p u := (Nat.mul_assoc ..).symm
    exact fix i k low high u ⟨x,eq ▸ x.2⟩

end CatLib.RankFour
