module

public import CatLib.FusionCategory.Center.CharacterConstituents
public import CatLib.FusionCategory.Center.CodegreeFirstMoment
public import CatLib.FusionCategory.Indicators.ShortMomentBounds
public import CatLib.FusionCategory.Sphericalization.PerronConjugate
public import CatLib.FusionCategory.Center.InducedCharactersExist
public import CatLib.FusionRing.CharacterColumns
public import CatLib.FusionRing.CharacterCompleteness
public import Mathlib.Algebra.Order.Chebyshev

/-! # Global reciprocal-square moment inequalities

For a positive embedding of the dimension character, Lemma 4.8 of
Dong–Palcoux–Plessis bounds the sum of the reciprocal-square formal codegrees.
The statements also apply to partial families of complex characters.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory CategoryTheory.MonoidalCategory CatLib CharacterProjector
open scoped Classical ComplexConjugate
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]

/-- Central induction contributes one twist-one atom for each distinct character.
Repeated codegrees are counted with their character multiplicity. -/
theorem distinct_codegrees_twist_mass {ι : Type*} [Fintype ι] (p : PivotalStructure C)
    (hs : p.IsSpherical) (σ : ℂ ≃ₐ[ℚ] ℂ) (χ : ι → GrothendieckRing C →+* ℂ)
    (sep : ∀ i j : ι, i ≠ j → ∃ l : SimpleClass C,
      χ i (GrothendieckRing.of l.rep) ≠ χ j (GrothendieckRing.of l.rep)) :
    (∑ i, ((dualCodegree (χ i)).re)⁻¹^2) ≤ ∑ b : SimpleClass (Center C),
      if twistScalar ℂ (ribbonCenterOfSpherical ℂ p hs) b=1 then (σ (centerWeight p b)).re else 0 := by
  classical
  have nz (i) : dualCodegree (χ i) ≠ 0 := fun h => by
    simpa [h] using InducedUnit.dualCodegree_positive (χ i)
  obtain ⟨b,ev⟩ := InducedUnit.character_constituents_at p hs σ χ sep nz
  let r := ribbonCenterOfSpherical ℂ p hs
  let F (j : SimpleClass (Center C)) := if twistScalar ℂ r j=1 then (σ (centerWeight p j)).re else 0
  let B := b.trans (Function.Embedding.subtype (fun j => j ∈ inducedUnitSupport (C:=C)))
  have val (i) : F (B i)=((dualCodegree (χ i)).re)⁻¹^2 := by
    have tw := inducedUnitSupport_twist p r (centerBraidingTwist_induced p) (b i).1 (b i).2
    change (if twistScalar ℂ r (b i).1=1 then _ else _)=_
    rw [ite_eq_left tw]
    change (σ ((pivotalDimension ℂ p (b i).1.rep.1 /
      (∑ j : SimpleClass C,pivotalDimension ℂ p j.rep^2))^2)).re=_
    rw [map_pow,map_div₀,ev,div_right_comm,div_self ((map_ne_zero σ).mpr
      (sphericalGlobalDimension_ne_zero p hs)),one_div]
    rw [InducedUnit.dualCodegree_eq_sum_normSq]
    norm_cast
  have nn (j) : 0 ≤ F j := by
    dsimp [F]; split_ifs
    · exact ((centerMeasure_properties p hs).2.1 σ j).1
    · exact le_rfl
  calc
    _ = ∑ i, F (B i) := by simp only [val]
    _ = ∑ j ∈ Finset.univ.map B,F j := (Finset.sum_map _ B F).symm
    _ ≤ ∑ j,F j := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => nn j)

/-- Ostrik's reciprocal-square inequality for a complete or partial character table,
at every Galois conjugate of the global dimension (equation (2.2)). -/
theorem reciprocal_square_first_moment {ι : Type*} [Fintype ι] (p : PivotalStructure C)
    (hs : p.IsSpherical) (σ : ℂ ≃ₐ[ℚ] ℂ) {D : ℝ}
    (global : σ (∑ i : SimpleClass C,pivotalDimension ℂ p i.rep^2)=(D:ℂ))
    (χ : ι → GrothendieckRing C →+* ℂ)
    (sep : ∀ i j : ι, i ≠ j → ∃ l : SimpleClass C,
      χ i (GrothendieckRing.of l.rep) ≠ χ j (GrothendieckRing.of l.rep)) :
    2*(∑ i, ((dualCodegree (χ i)).re)⁻¹^2) ≤ 1+1/D := by
  linarith only [distinct_codegrees_twist_mass p hs σ χ sep,twistOne_first_moment p hs σ global]

omit [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
    [Fintype (SimpleClass C)] in
/-- The invariant cubic tensor multiplicity is the fusion coefficient of the dual
in the tensor square, including when the simple is not self-dual. -/
theorem finrank_triple_eq_dual_coefficient (p : PivotalStructure C) (X : C) [Simple X] :
    Module.finrank ℂ (𝟙_ C ⟶ tensorPowerObject (Xᘁ : C) 3) =
      fusionMultiplicity ℂ X X (Xᘁ : C) := by
  let := simple_rightDual ℂ X
  let e : tensorPowerObject (Xᘁ : C) 3 ≅ (Xᘁ : C) ⊗ ((Xᘁ : C) ⊗ (Xᘁ : C)) :=
    Iso.refl _ ⊗ᵢ (Iso.refl _ ⊗ᵢ (ρ_ _))
  let a := tensorLeftHomLinearEquiv ℂ (𝟙_ C) (Xᘁ : C) ((Xᘁ)ᘁ : C) ((Xᘁ : C) ⊗ (Xᘁ : C))
  let b := tensorRightHomLinearEquiv ℂ (((Xᘁ)ᘁ : C) ⊗ 𝟙_ C) X (Xᘁ : C) (Xᘁ : C)
  exact ((Linear.homCongr ℂ (Iso.refl _) e ≪≫ₗ a.symm ≪≫ₗ b.symm ≪≫ₗ
    Linear.homCongr ℂ (((ρ_ _) ≪≫ (p.iso.app X).symm) ⊗ᵢ Iso.refl X) (Iso.refl _)).finrank_eq).trans
    (simple_hom_finrank_swap ℂ (Xᘁ : C) (X ⊗ X)).symm

/-- At a positive embedding of the spherical dimensions the global short-moment
bounds apply to every family of distinct formal codegrees. The nonunit sums
are written by subtracting the unit contribution. -/
theorem global_reciprocal_square_bounds {ι : Type*} [Fintype ι] (p : PivotalStructure C)
    (hs : p.IsSpherical) (σ : ℂ ≃ₐ[ℚ] ℂ) {d : SimpleClass C → ℝ}
    (dim : ∀ i,‖σ (pivotalDimension ℂ p i.rep)‖=d i)
    (χ : ι → GrothendieckRing C →+* ℂ)
    (sep : ∀ i j : ι, i ≠ j → ∃ l : SimpleClass C,
      χ i (GrothendieckRing.of l.rep) ≠ χ j (GrothendieckRing.of l.rep)) :
    let D := ∑ i,d i^2
    let w := ∑ i,((dualCodegree (χ i)).re)⁻¹^2
    let S := (∑ i,d i) - 1
    let A := (∑ i,d i * (fusionMultiplicity ℂ i.rep i.rep (i.repᘁ : C) : ℝ)) - 1
    9*(D^2*w-D) ≤ D*(3*(D-1)+2*S) ∧
      36*(D^2*w-D) ≤ D*(10*(D-1)+8*S+2*A) := by
  intro D w S A
  have mass := distinct_codegrees_twist_mass p hs σ χ sep
  obtain ⟨h₂,h₃⟩ := spherical_short_indicator_bounds p hs σ
  have hD : (σ (∑ i : SimpleClass C,pivotalDimension ℂ p i.rep^2)).re=D := by
    simp only [D,map_sum,map_pow,Complex.re_sum]
    apply Finset.sum_congr rfl
    intro i _
    let z := σ (pivotalDimension ℂ p i.rep)
    have real : (z.re : ℂ)=z := Complex.conj_eq_iff_re.mp (sphericalDimension_galois_real p hs σ _)
    rw [← dim]
    change (z^2).re=‖z‖^2
    rw [←real,←Complex.ofReal_pow,Complex.ofReal_re,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  simp only [hD,dim,finrank_triple_eq_dual_coefficient p] at h₂ h₃
  have Dnn : 0≤D := Finset.sum_nonneg fun i _ => sq_nonneg (d i)
  have short₂ := (mul_le_mul_of_nonneg_left mass (mul_nonneg (by norm_num : (0:ℝ)≤9) Dnn)).trans h₂
  have short₃ := (mul_le_mul_of_nonneg_left mass (mul_nonneg (by norm_num : (0:ℝ)≤36) Dnn)).trans h₃
  constructor
  · dsimp only [S]; nlinarith only [mul_le_mul_of_nonneg_left short₂ Dnn]
  · dsimp only [S,A]; nlinarith only [mul_le_mul_of_nonneg_left short₃ Dnn]

omit [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))] in
/-- Lemma 4.8, equation (4.1), for any pseudo-unitary category. In the
commutative case a full list of characters gives all the formal codegrees. -/
theorem pseudoUnitary_global_reciprocal_square_bounds {ι : Type*} [Fintype ι] (pu : IsPseudoUnitary C)
    (χ : ι → GrothendieckRing C →+* ℂ)
    (sep : ∀ i j : ι, i ≠ j → ∃ l : SimpleClass C,
      χ i (GrothendieckRing.of l.rep) ≠ χ j (GrothendieckRing.of l.rep)) :
    let D := fusionGlobalFPDim (C:=C) ℂ
    let w := ∑ i,((dualCodegree (χ i)).re)⁻¹^2
    let S := (∑ i : SimpleClass C,fusionFPDim ℂ i.rep) - 1
    let A := (∑ i : SimpleClass C,fusionFPDim ℂ i.rep *
      (fusionMultiplicity ℂ i.rep i.rep (i.repᘁ : C) : ℝ)) - 1
    9*(D^2*w-D) ≤ D*(3*(D-1)+2*S) ∧
      36*(D^2*w-D) ≤ D*(10*(D-1)+8*S+2*A) := by
  let := fusionCategory_center ℂ C
  let : Finite (SimpleClass (Center C)) := FiniteAbelianCategory.finite_simples (k:=ℂ)
  let := Fintype.ofFinite (SimpleClass (Center C))
  obtain ⟨p,hs⟩ := IntrinsicSphericalization.spherical_of_pseudoUnitary pu
  obtain ⟨s,h⟩ := pu
  let σ : ℂ ≃ₐ[ℚ] ℂ := AlgEquiv.refl
  have eq : σ (∑ i : SimpleClass C,pivotalDimension ℂ p i.rep^2)=
      (fusionGlobalFPDim (C:=C) ℂ:ℂ) := (intrinsic_eq_spherical s p hs).symm.trans h
  have D : fusionGlobalFPDim (C:=C) ℂ = ∑ i : SimpleClass C, fusionFPDim ℂ i.rep^2 := by
    unfold fusionGlobalFPDim; congr 1; ext; simp
  simpa only [D] using global_reciprocal_square_bounds p hs σ
    (norm_galois_pivotalDimension_eq_of_global p hs σ eq) χ sep

omit [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))] in
/-- The reciprocal sum rule for the formal codegrees of a complete character
table on the original Grothendieck ring. -/
theorem sum_inv_dualCodegrees (χ : SimpleClass C → GrothendieckRing C →+* ℂ)
    (inj : Function.Injective χ) : ∑ i,((dualCodegree (χ i)).re)⁻¹ = 1 := by
  classical
  let R := fusionBasedRingData (C:=C) ℂ
  let E := (fusionCategorification (C:=C) ℂ).ringEquiv
  let ψ (i) := (χ i).comp E.toRingHom
  have basis (a i) : ψ a (R.basis i) = χ a (GrothendieckRing.of i.rep) :=
    congrArg (χ a) ((fusionCategorification (C:=C) ℂ).on_basis i)
  have diff : Function.Injective ψ := by
    intro i j he
    apply inj
    apply RingHom.ext
    intro x
    obtain ⟨a,rfl⟩ := E.surjective x
    exact DFunLike.congr_fun he a
  have dual (a i) : ψ a (R.basis (R.dual i)) = star (ψ a (R.basis i)) := by
    let := simple_rightDual ℂ i.rep
    rw [basis,basis]
    exact (congrArg (χ a) (GrothendieckRing.of_iso (SimpleClass.repOfIso (i.repᘁ : C)))).trans
      (character_dual_eq_conjugate (χ a) i)
  have cols := R.sum_inv_character_norm_sq ψ diff dual (fusionUnitClass ℂ) (fusionClassBasis_unit ℂ)
  simpa only [basis,InducedUnit.dualCodegree_eq_sum_normSq,Complex.normSq_eq_norm_sq,Complex.ofReal_re] using cols

/-- The reciprocal-square sum with one distinguished row. The remaining rows
have total mass `1-q i`, so Cauchy–Schwarz bounds their squared mass from below. -/
theorem reciprocal_square_lower_of_sum_one {ι : Type*} [Fintype ι] (q : ι → ℝ)
    (i : ι) (total : ∑ j,q j=1) :
    (1-q i)^2 ≤ ((Fintype.card ι : ℝ)-1)*((∑ j,q j^2)-q i^2) := by
  classical
  let T := (Finset.univ : Finset ι).erase i
  have size : (T.card : ℝ) = (Fintype.card ι:ℝ)-1 := by
    have h := Finset.card_erase_add_one (s:=Finset.univ) (Finset.mem_univ i)
    simp only [Finset.card_univ] at h
    exact eq_sub_of_add_eq (by exact_mod_cast h)
  have a := Finset.sum_erase_add (s:=Finset.univ) q (Finset.mem_univ i)
  have b := Finset.sum_erase_add (s:=Finset.univ) (fun j => q j^2) (Finset.mem_univ i)
  have first : ∑ j ∈ T,q j=1-q i := by linarith only [a,total]
  have second : ∑ j ∈ T,q j^2=(∑ j,q j^2)-q i^2 := by linarith only [b]
  simpa only [size,first,second] using sq_sum_le_card_mul_sum_sq (s:=T) (f:=q)

omit [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))] in
/-- The general Cauchy–Schwarz consequence of (4.1) for a commutative
pseudo-unitary fusion category. No division by the number of nonunit simples is needed. -/
theorem cubic_multiplicity_lower (pu : IsPseudoUnitary C)
    (comm : ∀ i j l : SimpleClass C, fusionMultiplicity ℂ i.rep j.rep l.rep =
      fusionMultiplicity ℂ j.rep i.rep l.rep) :
    let D := fusionGlobalFPDim (C:=C) ℂ
    let S := (∑ i : SimpleClass C,fusionFPDim ℂ i.rep) - 1
    let A := (∑ i : SimpleClass C,fusionFPDim ℂ i.rep *
      (fusionMultiplicity ℂ i.rep i.rep (i.repᘁ : C) : ℝ)) - 1
    18*(D-1)^2 ≤ ((Fintype.card (SimpleClass C):ℝ)-1)*(D*(A+4*S+5*D+13)-18) := by
  intro D S A
  let := fusionCategory_center ℂ C
  let : Finite (SimpleClass (Center C)) := FiniteAbelianCategory.finite_simples (k:=ℂ)
  let := Fintype.ofFinite (SimpleClass (Center C))
  obtain ⟨p,hs⟩ := IntrinsicSphericalization.spherical_of_pseudoUnitary pu
  obtain ⟨χ,sep⟩ := InducedUnit.exists_full_character_family p comm
  have inj : Function.Injective χ := by
    intro i j h
    by_contra ne
    obtain ⟨k,diff⟩ := sep i j ne
    exact diff (DFunLike.congr_fun h _)
  let q (i) := ((dualCodegree (χ i)).re)⁻¹
  let w := ∑ i,q i^2
  have sums : ∑ i,q i=1 := sum_inv_dualCodegrees χ inj
  obtain ⟨i,hi⟩ := characters_exhaustive (simpleBasis (C:=C) ℂ) χ inj rfl (pivotalCharacter p)
  have mass := pseudoUnitary_global_reciprocal_square_bounds pu χ sep
  obtain ⟨s,ds⟩ := pu
  have global : ∑ j : SimpleClass C, pivotalDimension ℂ p j.rep^2 = (D:ℂ) :=
    (intrinsic_eq_spherical s p hs).symm.trans ds
  have pivotal : dualCodegree (pivotalCharacter p)=(D:ℂ) := by
    rw [←global,dualCodegree]
    apply Finset.sum_congr rfl
    intro j _
    simp only [pivotalCharacter_of,sq]
    exact congrArg (pivotalDimension ℂ p j.rep * ·)
      (congrArg (TensorCategory.unitEndEquiv (k:=ℂ) (C:=C)).symm (hs j.rep).symm)
  have qi : q i=D⁻¹ := by simp [q,hi,pivotal]
  have pos : 0<D := by simpa only [hi,pivotal,Complex.ofReal_re] using InducedUnit.dualCodegree_positive (χ i)
  change _ ∧ 36*(D^2*w-D) ≤ D*(10*(D-1)+8*S+2*A) at mass

  let r : ℝ := Fintype.card (SimpleClass C)
  have rpos : 0≤r-1 := by
    have ne : Nonempty (SimpleClass C) := ⟨i⟩
    have h : 1≤Fintype.card (SimpleClass C) := Fintype.card_pos
    exact sub_nonneg.mpr (by dsimp only [r]; exact_mod_cast h)
  have cs := reciprocal_square_lower_of_sum_one q i sums
  change (1-q i)^2 ≤ (r-1)*(w-q i^2) at cs
  rw [qi] at cs
  field_simp [pos.ne'] at cs
  have shifted : 18*D^2*w ≤ D*(A+4*S+5*D+13) := by nlinarith only [mass.2]
  have spread := mul_le_mul_of_nonneg_left shifted rpos
  change 18*(D-1)^2 ≤ (r-1)*(D*(A+4*S+5*D+13)-18)
  nlinarith only [cs,spread]

omit [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))] in
/-- Equation (4.2) is the rank-four specialization of the general bound. -/
theorem rank_four_cubic_multiplicity_lower (pu : IsPseudoUnitary C)
    (comm : ∀ i j l : SimpleClass C, fusionMultiplicity ℂ i.rep j.rep l.rep =
      fusionMultiplicity ℂ j.rep i.rep l.rep)
    (rank : Fintype.card (SimpleClass C)=4) :
    let D := fusionGlobalFPDim (C:=C) ℂ
    let S := (∑ i : SimpleClass C,fusionFPDim ℂ i.rep) - 1
    let A := (∑ i : SimpleClass C,fusionFPDim ℂ i.rep *
      (fusionMultiplicity ℂ i.rep i.rep (i.repᘁ : C) : ℝ)) - 1
    D-25-4*S+24/D ≤ A := by
  intro D S A
  have h := cubic_multiplicity_lower pu comm
  change 18*(D-1)^2 ≤ ((Fintype.card (SimpleClass C):ℝ)-1)*(D*(A+4*S+5*D+13)-18) at h
  rw [rank] at h
  norm_num at h
  have pos : 0<D := by
    have repr : D = ∑ i : SimpleClass C, fusionFPDim ℂ i.rep ^ 2 := by
      unfold D fusionGlobalFPDim; congr 1; ext; simp
    rw [repr]
    exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨fusionUnitClass ℂ, Finset.mem_univ _,
      sq_pos_of_pos (fusionFPDim_simple_character.1 _)⟩
  have frac : 24/D ≤ A-D+25+4*S := (div_le_iff₀ pos).mpr (by nlinarith only [h])
  linarith only [frac]

end CatLib.FusionCenter
