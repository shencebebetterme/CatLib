module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.RealCharacterFrame
public import CatLib.Classification.RankFour.SphericalDescent
public import CatLib.FusionCategory.Center.InducedPartialCharacters
public import CatLib.FusionCategory.Grothendieck.TableCharacter
public import CatLib.FusionCategory.Indicators.ShortMomentBounds

/-! # Central induction and the rank-four short moment bounds -/
@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory CategoryTheory.MonoidalCategory CatLib CatLib.FusionCenter
open CatLib.CharacterProjector CatLib.SelfDualSphericalization
open scoped Classical

set_option backward.isDefEq.respectTransparency false
attribute [local instance] centerRigid

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]

omit [Fintype (SimpleClass C)] [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))] in
/-- The cubic invariant tensors of a self-dual simple count its diagonal fusion coefficient. -/
theorem finrank_selfDual_triple (sd : SelfDualSimples C) (i : SimpleClass C) :
    Module.finrank ℂ (𝟙_ C ⟶ tensorPowerObject (i.repᘁ : C) 3)=
      fusionMultiplicity ℂ i.rep i.rep i.rep := by
  let s := (sd i).some
  let X := i.rep
  let A : tensorPowerObject (Xᘁ : C) 3 ≅ X ⊗ (X ⊗ X) :=
    s.symm ⊗ᵢ (s.symm ⊗ᵢ ((ρ_ (Xᘁ)) ≪≫ s.symm))
  exact ((Linear.homCongr ℂ (Iso.refl (𝟙_ C)) A) ≪≫ₗ
    (tensorLeftHomLinearEquiv ℂ (𝟙_ C) X (Xᘁ) (X ⊗ X)).symm ≪≫ₗ
    Linear.homCongr ℂ ((ρ_ (Xᘁ)) ≪≫ s.symm) (Iso.refl (X ⊗ X))).finrank_eq

/-- A rank-independent lower bound for the weight of twist one. Central induction
contributes the square reciprocal codegree of every member of a character family. -/
theorem codegree_atom_mass {ι : Type*} [Fintype ι] (p : PivotalStructure C)
    (hs : p.IsSpherical) (sd : SelfDualSimples C) (σ : ℂ ≃ₐ[ℚ] ℂ)
    (χ : ι → GrothendieckRing C →+* ℂ) (inj : Function.Injective χ) :
    (∑ a, (σ (((codegree (χ a))⁻¹)^2)).re) ≤
      ∑ b : SimpleClass (Center C),
        if twistScalar ℂ (ribbonCenterOfSpherical ℂ p hs) b=1 then (σ (centerWeight p b)).re else 0 := by
  classical
  obtain ⟨b,ev⟩ := InducedUnit.constituents_of_selfDual_characters p hs sd χ inj
  let r := ribbonCenterOfSpherical ℂ p hs
  let F (j : SimpleClass (Center C)) := if twistScalar ℂ r j=1 then (σ (centerWeight p j)).re else 0
  let B := b.trans (Function.Embedding.subtype (fun j => j ∈ inducedUnitSupport (C:=C)))
  have evalB (i) : F (B i)=(σ (((codegree (χ i))⁻¹)^2)).re := by
    have twist := inducedUnitSupport_twist p r (centerBraidingTwist_induced p) (b i).1 (b i).2
    change (if twistScalar ℂ r (b i).1=1 then _ else _) = _
    rw [ite_eq_left twist]
    change (σ ((pivotalDimension ℂ p (b i).1.rep.1 / _) ^ 2)).re=_
    rw [ev]
    rw [div_right_comm,div_self (sphericalGlobalDimension_ne_zero p hs),one_div]
  have pos (j) : 0≤F j := by
    dsimp [F]
    split_ifs
    · exact (centerMeasure_properties p hs).2.1 σ j |>.1
    · exact le_rfl
  calc
    _ = ∑ i, F (B i) := by simp only [evalB]
    _ = ∑ j ∈ Finset.univ.map B, F j := (Finset.sum_map _ B F).symm
    _ ≤ ∑ j,F j := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => pos j)

variable (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C) (hu : e 0=fusionUnitClass ℂ)

omit [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))] in
include sd hu in
/-- A real character frame gives a family of ordinary ring characters with
prescribed codegrees at any rational automorphism of the complex numbers. -/
theorem real_frame_ring_characters (σ : ℂ ≃ₐ[ℚ] ℂ) {d : Fin 4 → ℝ}
    (R : (Parameters.read (ordinaryTensor e)).RealCharacterFrame d) :
    ∃ χ : Fin 4 → GrothendieckRing C →+* ℂ,Function.Injective χ ∧
      ∀ a, σ (codegree (χ a))=(R.degree a : ℂ) := by
  classical
  let P := Parameters.read (ordinaryTensor e)
  have eq := read_ordinaryTensor sd e hu
  have char (a) := R.character a
  have extended (a : Fin 4) : ∃ χ : GrothendieckRing C →+* ℝ,
      ∀ i, χ (GrothendieckRing.of (e i).rep)=R.row a i := by
    apply ModularDimension.character_of_table e (R.row a)
    · rw [←hu,Equiv.symm_apply_apply,(char a).1]
      exact one_ne_zero
    · intro i j
      have h := (char a).2 i j
      simpa only [eq,ordinaryTensor,Int.cast_natCast] using h
  choose ξ hξ using extended
  let χ (a) := σ.symm.toRingEquiv.toRingHom.comp (Complex.ofRealHom.comp (ξ a))
  have hj : Function.Injective χ := by
    intro a b same
    apply (Matrix.linearIndependent_row_iff_isUnit.mpr R.independent).injective
    ext i
    have diff := DFunLike.congr_fun same (GrothendieckRing.of (e i).rep)
    simpa [χ,hξ] using diff
  have codeg (a) : σ (codegree (χ a))=(R.degree a : ℂ) := by
    rw [codegree,←e.sum_comp,Parameters.RealCharacterFrame.degree]
    simp [χ,hξ]
  exact ⟨χ,hj,codeg⟩

include sd hu in
/-- The indicator bounds specialized to a real character frame of the ordinary
fusion table. The first character may be a Galois conjugate of the spherical
dimension character. -/
theorem spherical_frame_short_moments_of_norm (p : PivotalStructure C) (hs : p.IsSpherical)
    (σ : ℂ ≃ₐ[ℚ] ℂ) {d : Fin 4 → ℝ}
    (R : (Parameters.read (ordinaryTensor e)).RealCharacterFrame d)
    (norm : ∀ i, ‖σ (pivotalDimension ℂ p (e i).rep)‖ = d i) :
    let D := R.degree 0
    let Q := ∑ a,((R.degree a)⁻¹)^2
    let S := ∑ i,d i
    let A := ∑ i,d i*((ordinaryTensor e i i i):ℝ)
    9*D*Q≤3*D+4+2*S ∧ 36*D*Q≤10*D+16+8*S+2*A := by
  classical
  obtain ⟨χ,hj,codeg⟩ := real_frame_ring_characters sd e hu σ R
  have atom := codegree_atom_mass p hs sd σ χ hj
  simp only [map_pow,map_inv₀,codeg,←Complex.ofReal_inv,←Complex.ofReal_pow,Complex.ofReal_re] at atom
  obtain ⟨short₂,short₃⟩ := spherical_short_indicator_bounds p hs σ
  have G : (σ (∑ i : SimpleClass C,pivotalDimension ℂ p i.rep^2)).re=R.degree 0 := by
    rw [←e.sum_comp,Parameters.RealCharacterFrame.degree,R.first]
    simp only [map_sum,map_pow,Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    let z := σ (pivotalDimension ℂ p (e i).rep)
    have real : (z.re:ℂ)=z := Complex.conj_eq_iff_re.mp (sphericalDimension_galois_real p hs σ _)
    change (z^2).re=d i^2
    rw [←norm]
    change (z^2).re=‖z‖^2
    rw [←real,←Complex.ofReal_pow,Complex.ofReal_re,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have S : (∑ i : SimpleClass C, ‖σ (pivotalDimension ℂ p i.rep)‖) = ∑ i,d i := by
    rw [←e.sum_comp]; simp only [norm]
  have A : (∑ i : SimpleClass C, ‖σ (pivotalDimension ℂ p i.rep)‖*
      Module.finrank ℂ (𝟙_ C ⟶ tensorPowerObject (i.repᘁ : C) 3)) =
      ∑ i,d i*((ordinaryTensor e i i i):ℝ) := by
    rw [←e.sum_comp]
    simp only [norm,finrank_selfDual_triple sd,ordinaryTensor,categoryTable,Int.cast_natCast]
  rw [G,S] at short₂ short₃
  rw [A] at short₃
  exact ⟨(mul_le_mul_of_nonneg_left atom (mul_nonneg (by norm_num) (R.degree_pos 0).le)).trans short₂,
    (mul_le_mul_of_nonneg_left atom (mul_nonneg (by norm_num) (R.degree_pos 0).le)).trans short₃⟩

include sd hu in
/-- Positive-character specialization of the norm formulation. -/
theorem spherical_frame_short_moments (p : PivotalStructure C) (hs : p.IsSpherical)
    (σ : ℂ ≃ₐ[ℚ] ℂ) {d : Fin 4 → ℝ}
    (R : (Parameters.read (ordinaryTensor e)).RealCharacterFrame d)
    (dims : ∀ i, σ (pivotalDimension ℂ p (e i).rep)=(d i : ℂ)) (pos : ∀ i, 0≤d i) :
    let D := R.degree 0
    let Q := ∑ a,((R.degree a)⁻¹)^2
    let S := ∑ i,d i
    let A := ∑ i,d i*((ordinaryTensor e i i i):ℝ)
    9*D*Q≤3*D+4+2*S ∧ 36*D*Q≤10*D+16+8*S+2*A :=
  spherical_frame_short_moments_of_norm sd e hu p hs σ R fun i => by
    rw [dims,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pos i)]

end CatLib.RankFour
