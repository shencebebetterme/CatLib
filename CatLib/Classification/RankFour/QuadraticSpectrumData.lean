/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 22:25:12 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.SignedPerronBound

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.QuadraticSpectrum
public import CatLib.Classification.RankFour.CentralDimensionField
public import CatLib.Classification.RankFour.FixedQuadraticDescent

/-! # The two quadratic orbits and their complements for an actual category

The quadratic field and both field embeddings come from the simple
dimensions of the sphericalization. Its global dimension may take the
same value on both embeddings. The two signed character rows remain
distinct in that case.
-/
@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory SelfDualSphericalization IntermediateField Polynomial
open scoped Classical IntermediateField Polynomial
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- The two global-dimension embeddings are listed first in each
factorization. The larger signed embedding is first, as in §7. -/
structure QuadraticSpectrumData (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C) where
  σ : ℂ ≃ₐ[ℚ] ℂ
  τ : ℂ ≃+* ℂ
  pair : ∀ z : signedDimensionField sd,
    ((Algebra.trace ℚ (signedDimensionField sd) z:ℚ):ℂ)=(z:ℂ)+τ z ∧
    ((Algebra.norm ℚ z:ℚ):ℂ)=(z:ℂ)*τ z
  signed_mem : σ (signedSquaredDimension sd)∈signedDimensionField sd
  f : Fin 4 → ℝ
  g : Fin 4 → ℝ
  f_pos : ∀ i,0<f i
  g_pos : ∀ i,0<g i
  ordinary : tensorCasimirPolynomial (ordinaryTensor e)=∏ i,(X-Polynomial.C (f i:ℂ))
  signed : tensorCasimirPolynomial (signedTensor sd e)=∏ i,(X-Polynomial.C (g i:ℂ))
  fp : f 0=fusionGlobalFPDim (C:=C) ℂ
  fp' : f 1=(τ (f 0:ℂ)).re
  dim : g 0=(σ (signedSquaredDimension sd)).re
  dim' : g 1=(τ (σ (signedSquaredDimension sd))).re
  larger : g 1≤g 0

private theorem map_row {P : Parameters} {a : Fin 4 → ℂ} (h : P.IsCharacter a) (σ : ℂ ≃+* ℂ) :
    P.IsCharacter (σ ∘ a) := ⟨by simp [h.1],fun i j => by simpa using congrArg σ (h.2 i j)⟩

/-- A nonspherical category in the quadratic dimension branch has genuine
paired ordinary and signed factorizations. -/
theorem exists_quadratic_spectrum_of_common_field (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0=fusionUnitClass ℂ) (common : signedDimensionField sd = ℚ⟮(fusionGlobalFPDim (C:=C) ℂ : ℂ)⟯)
    (degree : Module.finrank ℚ ℚ⟮(fusionGlobalFPDim (C:=C) ℂ:ℂ)⟯=2) :
    Nonempty (QuadraticSpectrumData sd e) := by
  let K := signedDimensionField sd
  let D := fusionGlobalFPDim (C:=C) ℂ
  let E := signedSquaredDimension sd
  have rank : Fintype.card (SimpleClass C)=4 := by simpa using (Fintype.card_congr e).symm
  have degreeK : Module.finrank ℚ K=2 := by
    change Module.finrank ℚ (signedDimensionField sd)=2
    rwa [common]
  have Dmem : (D:ℂ)∈K := perron_mem_signedDimensionField sd
  have irr : ¬∃ q : ℚ,(q:ℂ)=(D:ℂ) := by
    rintro ⟨q,cast⟩
    have small : ℚ⟮(D:ℂ)⟯≤⊥ := adjoin_simple_le_iff.mpr (IntermediateField.mem_bot.mpr ⟨q,cast⟩)
    rw [le_antisymm small bot_le,IntermediateField.finrank_bot] at degree
    contradiction
  obtain ⟨τ,move,pair⟩ := RankThree.quadratic_embedding_pair K degreeK Dmem irr
  let a (i : Fin 4) := positiveLiftDimension sd (e i)
  have amem (i) : a i∈K := subset_adjoin ℚ _ ⟨e i,rfl⟩
  have am : ∑ i,a i^2=E := e.sum_comp (fun j => (positiveLiftDimension sd j)^2)
  have Emem : E∈K := am ▸ K.sum_mem (fun i _ => K.pow_mem (amem i) 2)
  let : FiniteDimensional ℚ K := (signedDimensionField_finite sd).1
  obtain ⟨σ,choice,order⟩ : ∃ σ : ℂ ≃+* ℂ, (σ=RingEquiv.refl ℂ ∨ σ=τ) ∧ (τ (σ E)).re≤(σ E).re := by
    by_cases le : (τ E).re≤E.re
    · exact ⟨RingEquiv.refl ℂ,Or.inl rfl,le⟩
    · exact ⟨τ,Or.inr rfl,by rw [(trace_conjugate pair Emem).2];exact le_of_not_ge le⟩
  let S := Parameters.read (signedTensor sd e)
  let O := Parameters.read (ordinaryTensor e)
  have st : S.tensor=signedTensor sd e := read_signedTensor sd e hu
  have ot : O.tensor=ordinaryTensor e := read_ordinaryTensor sd e hu
  have signed : S.IsCharacter a := ⟨by simp [a,hu,positiveLiftDimension_unit],fun i j => by
    rw [st];exact (positiveLiftDimension_mul sd (e i) (e j)).trans (e.sum_comp _).symm⟩
  have moveRow : a≠τ ∘ a := by
    intro fixed
    let L := τ.toRatAlgEquiv.toLinearMap-(LinearMap.id : ℂ →ₗ[ℚ] ℂ)
    have incl : K.toSubalgebra.toSubmodule≤L.ker := by
      rw [signedDimensionField_span,Submodule.span_le]
      rintro _ ⟨i,rfl⟩
      obtain ⟨i,rfl⟩ := e.surjective i
      exact sub_eq_zero.mpr (congrFun fixed i).symm
    exact move (sub_eq_zero.mp (show τ (D:ℂ)-(D:ℂ)=0 from incl Dmem))
  have moved : σ ∘ a≠τ ∘ (σ ∘ a) := by
    rcases choice with eq|eq
    · rw [eq];exact moveRow
    · rw [eq];exact fun h => moveRow (funext (fun i => τ.injective (congrFun h i)))
  have real {z : ℂ} (h : z.im=0) : (z.re:ℂ)=z := Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr h)
  have sa (ρ : ℂ ≃+* ℂ) : ∑ i,ρ (a i)^2=((ρ E).re:ℂ) := by
    have re : ((ρ E).re:ℂ)=ρ E := real (signed_dimension_perron_bound sd ρ.toRatAlgEquiv).1
    rw [re,←am,map_sum];simp
  obtain ⟨g,gpos,g0,g1,gpoly⟩ := S.factorization_with_pair (by rw [st];exact signedTensor_associative sd e)
    (map_row signed σ) (map_row (map_row signed σ) τ) moved (sa σ) (sa (σ.trans τ))
  obtain ⟨χ,pos⟩ := exists_positive_grothendieck_character (C:=C)
  let ρ := Complex.ofRealHom.comp χ
  let d (i : Fin 4) := ρ (GrothendieckRing.of (e i).rep)
  have dm : ∑ i,d i^2=(D:ℂ) := by
    rw [show D=fusionGlobalFPDim (C:=C) ℂ from rfl,ModularDimension.globalFPDim_of_character χ pos,Complex.ofReal_sum,←e.sum_comp]
    simp [d,ρ]
  have ordinary : O.IsCharacter d := by
    constructor
    · change ρ (GrothendieckRing.of (e 0).rep)=1
      rw [hu,GrothendieckRing.of_iso (fusionUnitClassRepIso ℂ),GrothendieckRing.of_unit,map_one]
    · intro i j
      change ρ _*ρ _=_
      rw [←map_mul,←GrothendieckRing.of_tensor,GrothendieckRing.of_eq_sum_simples ℂ,←e.sum_comp,ot]
      simp [ordinaryTensor,categoryTable,d,fusionMultiplicity,zsmul_eq_mul]
  have dd : d≠τ ∘ d := by
    intro h
    apply move
    rw [←dm,map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_pow];exact congrArg (·^2) (congrFun h i).symm
  have om : ∑ i,(τ ∘ d) i^2=((τ (D:ℂ)).re:ℂ) := by
    rw [real (globalFPDim_conjugate_positive sd τ).2,←dm,map_sum];simp
  obtain ⟨f,fpos,f0,f1,fpoly⟩ := O.factorization_with_pair (by rw [ot];exact ordinaryTensor_associative e)
    ordinary (map_row ordinary τ) dd dm om
  have smem : σ E∈K := by rcases choice with rfl|rfl; exacts [Emem,(trace_conjugate pair Emem).1]
  refine ⟨⟨σ.toRatAlgEquiv,τ,pair,smem,f,g,fpos,gpos,ot ▸ fpoly,st ▸ gpoly,f0,?_,g0,g1,?_⟩⟩
  · rw [f0];exact f1
  · rw [g1,g0];exact order

/-- The common field supplied by nonsphericality gives the two factorizations. -/
theorem exists_quadratic_spectrum (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0=fusionUnitClass ℂ) (ns : ¬AdmitsSphericalStructure C)
    (degree : Module.finrank ℚ ℚ⟮(fusionGlobalFPDim (C:=C) ℂ:ℂ)⟯=2) :
    Nonempty (QuadraticSpectrumData sd e) :=
  exists_quadratic_spectrum_of_common_field sd e hu (signedDimensionField_eq_perron_of_nonspherical sd
    ((Fintype.card_congr e).symm.trans (Fintype.card_fin 4)) ns) degree

end CatLib.RankFour
