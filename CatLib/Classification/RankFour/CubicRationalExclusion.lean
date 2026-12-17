/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:13:18 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.CubicMinimalMass
public import CatLib.Classification.RankFour.CubicDimensionRows
public import CatLib.FusionCategory.Sphericalization.CodegreeQuotient

/-! # The ordinary and signed cubic formal codegrees are irrational -/
@[expose] public section
noncomputable section
open CategoryTheory IntermediateField CatLib.SelfDualSphericalization
open scoped Classical IntermediateField
namespace CatLib.RankFour

/-- A nonvanishing character spanning a cyclic cubic field has an
irrational codegree. The putative rational alternatives give either a
nonsquare discriminant or squared dimension equal to the rank. -/
theorem Parameters.cubic_codegree_irrational (P : Parameters) {d : Fin 4 → ℂ}
    (h : P.IsCharacter d) (nonzero : ∀ i,d i ≠ 0)
    (degree : Module.finrank ℚ (adjoin ℚ (Set.range d))=3)
    [IsGalois ℚ (adjoin ℚ (Set.range d))] : ¬ ∃ t : ℚ,(t:ℂ)=∑ i,d i^2 := by
  classical
  let K := adjoin ℚ (Set.range d)
  let x (i : Fin 4) : K := ⟨d i,subset_adjoin ℚ _ ⟨i,rfl⟩⟩
  rintro ⟨t,ht⟩
  have it : IsIntegral ℤ t := (isIntegral_algebraMap_iff (B:=ℂ)).mp (show IsIntegral ℤ (t:ℂ) by
    rw [ht];exact IsIntegral.sum _ (fun i _ => (h.integral i).pow 2))
  obtain ⟨z,ez⟩ := IsIntegrallyClosed.isIntegral_iff.mp it
  change (z:ℚ)=t at ez
  have mass : ∑ i,d i^2=(z:ℂ) := ht.symm.trans (by exact_mod_cast ez.symm)
  have mreal : (∑ i,(d i).re^2:ℝ)=z := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_sum,Complex.ofReal_pow,Complex.ofReal_intCast,h.real] using mass
  have zp : 0<z := by
    have pos : 0<∑ i,(d i).re^2 := Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨0,Finset.mem_univ _,by simp [h.1]⟩
    rw [mreal] at pos; exact_mod_cast pos
  have nz : ∑ i,d i^2 ≠ 0 := by rw [mass];exact_mod_cast zp.ne'
  obtain ⟨F⟩ := P.cubic_frame h degree nz
  let f := ∑ i,F.r i^2
  have fr : (f:ℂ)=∑ i,(F.r i:ℂ)^2 := by simp [f]
  have fp : 0<f := Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨0,Finset.mem_univ _,by simp [F.rational.1]⟩
  have col := character_weighted_columns 0 (Parameters.cubicCharacterMatrix F.r F.τ d)
    F.unit (Parameters.cubicCodegrees F.r F.τ d) F.diag F.nz F.orthogonal 0
  simp only [F.unit] at col
  rw [Fin.sum_univ_succ] at col
  change 1/(∑ i,(F.r i:ℂ)^2)+(∑ i, 1/(F.τ i (∑ l,d l^2)))=1 at col
  rw [←fr,mass] at col
  simp only [map_intCast,Fin.sum_univ_three] at col
  have dioph : (f-1)*(z-3)=3 := by
    have fn : (f:ℂ)≠0 := by exact_mod_cast fp.ne'
    have zn : (z:ℂ)≠0 := by exact_mod_cast zp.ne'
    field_simp [fn,zn] at col
    apply Int.cast_injective (α:=ℂ)
    push_cast
    linear_combination -col
  have z3 : 3<z := by
    by_contra! small
    have := mul_nonpos_of_nonneg_of_nonpos (show 0≤f-1 by omega) (show z-3≤0 by omega)
    omega
  have zdvd : z-3 ∣ 3 := ⟨f-1,by rw [mul_comm];exact dioph.symm⟩
  have bound := Int.le_of_dvd (by decide : (0:ℤ)<3) zdvd
  have upper : z≤6 := by omega
  have cases : z=4 ∨ (z=6 ∧ f=2) := by
    interval_cases z <;> norm_num at dioph ⊢ <;> omega
  rcases cases with four|⟨six,two⟩
  · have sq := h.sq_eq_one_of_mass_four nonzero (by rw [mass,four];norm_num)
    have bot : K=⊥ := by
      apply le_antisymm _ bot_le
      apply adjoin_le_iff.mpr
      rintro _ ⟨i,rfl⟩
      rcases sq_eq_one_iff.mp (sq i) with plus|minus
      · rw [plus]; exact IntermediateField.one_mem _
      · rw [minus]; exact IntermediateField.neg_mem _ (IntermediateField.one_mem _)
    change Module.finrank ℚ K=3 at degree
    rw [bot, IntermediateField.finrank_bot] at degree
    contradiction
  · obtain ⟨m,hm⟩ := F.discriminant_square h degree
    have H : ∑ i,x i^2=algebraMap ℚ K 6 := by
      apply Subtype.ext
      calc
        _ = ∑ i,d i^2 := by simp [x]
        _ = 6 := mass.trans (by rw [six];norm_num)
        _ = _ := ((K.val.commutes 6).trans (map_ofNat (algebraMap ℚ ℂ) 6)).symm
    change ((m^2:ℤ):ℚ) = _*Algebra.norm ℚ (∑ i,x i^2) at hm
    have fr' : (∑ i,(F.r i:ℚ)^2) = 2 := by exact_mod_cast two
    rw [H,Algebra.norm_algebraMap,show Module.finrank ℚ K=3 from degree,fr'] at hm
    have bad : m^2=432 := by exact_mod_cast (show ((m^2:ℤ):ℚ)=432 by norm_num at hm ⊢;exact hm)
    have lo : -21≤m := by nlinarith [sq_nonneg (m+21)]
    have hi : m≤21 := by nlinarith [sq_nonneg (m-21)]
    interval_cases m <;> norm_num at bad

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- Under the cubic hypothesis in §8, the codegree of the signed spherical
dimension character is cubic as well. -/
theorem signed_codegree_cubic_of_degree (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0=fusionUnitClass ℂ)
    (degree : Module.finrank ℚ ℚ⟮(fusionGlobalFPDim (C:=C) ℂ:ℂ)⟯=3) :
    ℚ⟮signedSquaredDimension sd⟯ = ℚ⟮(fusionGlobalFPDim (C:=C) ℂ:ℂ)⟯ := by
  obtain ⟨_,h,_,sf,_,_⟩ := cubic_dimension_rows_of_degree sd e hu degree
  let a (i : Fin 4) := positiveLiftDimension sd (e i)
  let S := Parameters.read (signedTensor sd e)
  let K := ℚ⟮(fusionGlobalFPDim (C:=C) ℂ:ℂ)⟯
  have range : Set.range a=Set.range (positiveLiftDimension sd) := by
    ext z;constructor
    · rintro ⟨i,rfl⟩;exact ⟨e i,rfl⟩
    · rintro ⟨i,rfl⟩;exact ⟨e.symm i,by simp [a]⟩
  change adjoin ℚ (Set.range a)=K at sf
  have same : signedDimensionField sd=K := (congrArg (adjoin ℚ) range).symm.trans sf
  let : IsGalois ℚ K := perronField_galois_of_eq sd same
  let : IsGalois ℚ (adjoin ℚ (Set.range a)) := sf ▸ inferInstanceAs (IsGalois ℚ K)
  have nz (i) : a i≠0 := by
    let d := dimensionCharacters sd
    rw [show a i=(d.signed (e i):ℂ) from (d.signed_eq _).symm]
    exact_mod_cast d.signed_ne_zero (e i)
  have E : signedSquaredDimension sd=∑ i,a i^2 := (e.sum_comp _).symm
  have irr := S.cubic_codegree_irrational h nz (by rw [sf];exact degree)
  rw [←E] at irr
  let L := ℚ⟮signedSquaredDimension sd⟯
  have incl : L≤K := adjoin_simple_le_iff.mpr (by
    rw [E];apply K.sum_mem;intro i _
    exact K.pow_mem (sf ▸ subset_adjoin ℚ _ ⟨i,rfl⟩) 2)
  let : FiniteDimensional ℚ K := FiniteDimensional.of_finrank_pos (show 0<Module.finrank ℚ K by rw [degree];decide)
  have dvd := finrank_dvd_of_le_right incl
  rw [show Module.finrank ℚ K=3 from degree] at dvd
  rcases (by decide : Nat.Prime 3).eq_one_or_self_of_dvd _ dvd with one|three
  · have bot : L=⊥ := finrank_eq_one_iff.mp one
    exact (irr (adjoin_simple_eq_bot_iff.mp bot)).elim
  · exact eq_of_le_of_finrank_le incl (by rw [three,degree])

/-- The nonspherical specialization of the cubic field argument. -/
theorem signed_codegree_cubic (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0=fusionUnitClass ℂ) (_none : ¬AdmitsSphericalStructure C)
    (degree : Module.finrank ℚ ℚ⟮(fusionGlobalFPDim (C:=C) ℂ:ℂ)⟯=3) :
    ℚ⟮signedSquaredDimension sd⟯ = ℚ⟮(fusionGlobalFPDim (C:=C) ℂ:ℂ)⟯ :=
  signed_codegree_cubic_of_degree sd e hu degree

end CatLib.RankFour
