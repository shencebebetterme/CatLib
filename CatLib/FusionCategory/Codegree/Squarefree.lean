/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 02:00:17 +08:00
-/
module

public import CatLib.FusionCategory.Codegree.Formal
public import CatLib.Classification.RankTwo.MainTheorem
public import CatLib.FusionCategory.Center.DualCodegreeColumns

/-! # Formal codegrees with square-free norm -/

@[expose] public section
noncomputable section
namespace CatLib.Codegree
open CategoryTheory MonoidalCategory FusionCenter InducedUnit CharacterProjector
open scoped TensorProduct Classical IntermediateField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {f y : ℂ}

theorem of_spherical (p : PivotalStructure C) (hs : p.IsSpherical) :
    Witness C (∑ i : SimpleClass C, pivotalDimension ℂ p i.rep ^ 2) := by
  have e := dualCodegree_conjugate_pivotal p hs (RingEquiv.refl ℂ)
  rw [RingEquiv.refl_apply] at e
  rw [← e]
  exact of_character _

theorem integral_of_degree_one (h : IsIntegral ℤ f) (d : degree f = 1) :
    ∃ z : ℤ, f = (z:ℂ) := by
  rw [degree_eq h,minpoly.natDegree_eq_one_iff] at d
  obtain ⟨q,rfl⟩ := d
  have iq : IsIntegral ℤ q := (isIntegral_algebraMap_iff (B := ℂ)).mp h
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp iq
  exact ⟨z,by rw [← hz];simp⟩

theorem Witness.quadratic (h : Witness C f) (sf : Squarefree (absNorm f))
    (irr : ¬ ∃ z : ℤ, f = (z:ℂ)) :
    degree f = 2 ∧ SmallPowers f 1 ∧ Fintype.card (SimpleClass C) = 2 := by
  have p : 0 < degree f := minpoly.natDegree_pos h.dn.choose
  have ne : degree f ≠ 1 := fun e => irr (integral_of_degree_one h.dn.choose e)
  have u := h.degree_le_two sf
  have sm : SmallPowers f 1 := by
    intro q _
    have b := (Nat.squarefree_iff_factorization_le_one sf.ne_zero).mp sf q
    omega
  exact ⟨by omega,sm,(h.rank sm).trans (by omega)⟩

theorem perron_rank_two (P : RankTwo.Presentation ℂ C) :
    ∃ a : ℂ, (fusionGlobalFPDim (C := C) ℂ : ℂ) = 1+a^2 ∧ a^2 = 1 + P.n*a := by
  obtain ⟨χ,pos⟩ := exists_positive_grothendieck_character (C := C)
  let d := χ (GrothendieckRing.of P.x.rep)
  have hsq := congrArg (fun a => χ (P.ringEquiv a))
    (@QuadraticAlgebra.omega_pow_two_eq_add ℤ 1 (P.n : ℤ) _)
  have hd : d ^ 2 = 1 + (P.n : ℝ) * d := by
    simpa [d,P.generator,map_zsmul,zsmul_eq_mul] using hsq
  refine ⟨d,?_,by exact_mod_cast hd⟩
  have univ : (Finset.univ : Finset (SimpleClass C)) = {fusionUnitClass ℂ,P.x} := by
    ext i
    simp [P.labels i]
  rw [ModularDimension.globalFPDim_of_character χ pos,univ,Finset.sum_pair P.ne_unit.symm,
    GrothendieckRing.of_iso (fusionUnitClassRepIso ℂ),GrothendieckRing.of_unit,map_one,
    one_pow,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_pow]

/-- No sphericality hypothesis is needed for the codegree or the based ring. -/
theorem Witness.fibonacci (h : Witness C f) (sf : Squarefree (absNorm f))
    (irr : ¬ ∃ z : ℤ, f = (z:ℂ)) :
    f^2 - 5*f + 5 = 0 ∧ ∃ P : RankTwo.Presentation ℂ C, P.n = 1 := by
  obtain ⟨_,sm,rank⟩ := h.quadratic sf irr
  obtain ⟨σ,e⟩ := h.transitive sm of_perron
  obtain ⟨P⟩ := RankTwo.nonempty_presentation ℂ C rank
  obtain ⟨a,hp,ha⟩ := perron_rank_two P
  have one : P.n = 1 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (P.coefficient_le_one rank) with z|o
    · rw [z,Nat.cast_zero,zero_mul,add_zero] at ha
      apply False.elim
      apply irr
      refine ⟨2,σ.injective ?_⟩
      rw [e,hp,ha,map_intCast]
      norm_num
    · exact o
  refine ⟨σ.injective ?_,P,one⟩
  rw [one,Nat.cast_one,one_mul] at ha
  rw [map_add,map_sub,map_mul,map_pow,map_ofNat,e,hp,map_zero]
  linear_combination (a^2 + a - 1) * ha

theorem squarefree_codegrees (h : Witness C f) (sf : Squarefree (absNorm f)) :
    (∃ z : ℤ, f = (z:ℂ)) ∨
    ((f = (5 + (Real.sqrt 5:ℂ))/2 ∨ f = (5 - (Real.sqrt 5:ℂ))/2) ∧
      ∃ P : RankTwo.Presentation ℂ C, P.n = 1) := by
  by_cases e : ∃ z : ℤ, f = (z:ℂ)
  · exact .inl e
  obtain ⟨p,t⟩ := h.fibonacci sf e
  refine .inr ⟨?_,t⟩
  have q : (Real.sqrt 5:ℂ)^2 = 5 := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  have z : (f - (5+(Real.sqrt 5:ℂ))/2)*(f - (5-(Real.sqrt 5:ℂ))/2) = 0 := by
    linear_combination p - q/4
  exact (mul_eq_zero.mp z).imp sub_eq_zero.mp sub_eq_zero.mp

end CatLib.Codegree
