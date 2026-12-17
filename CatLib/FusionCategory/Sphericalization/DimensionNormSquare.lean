/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 23:20:52 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.PerronField
public import CatLib.FusionCategory.Sphericalization.DimensionField
public import CatLib.FusionCategory.Sphericalization.DimensionComparison
public import CatLib.NumberTheory.EmbeddingDeterminant

/-! # The square norm of the global-dimension ratio at full Perron degree -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory SelfDualSphericalization IntermediateField
open scoped Classical IntermediateField
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "D" => (fusionGlobalFPDim (C:=C) ℂ : ℂ)
local notation "K" => ℚ⟮D⟯

/-- If the global Perron dimension generates a number field of degree equal
to the rank, the quotient of the intrinsic and Perron global dimensions lies
in that field and its norm is the square of a nonzero integer. -/
theorem global_dimension_ratio_norm_square
    (full : Module.finrank ℚ K = Fintype.card I) :
    ∃ x : K, (x : ℂ) = categoricalDimOfIso ℂ (FusionCenter.simpleDoubleDualIso (C:=C) ℂ) / D ∧
      ∃ m : ℤ, Algebra.norm ℚ x = (m : ℚ)^2 ∧ m ≠ 0 := by
  let : Nonempty I := ⟨fusionUnitClass (C:=C) ℂ⟩
  let : FiniteDimensional ℚ K := FiniteDimensional.of_finrank_pos (full ▸ Fintype.card_pos)
  obtain ⟨perron,sd⟩ := perronField_of_full_degree full
  have common := signedDimensionField_eq_perron sd full
  let d (i : I) : K := ⟨fusionFPDim ℂ i.rep,perron i⟩
  let a (i : I) : K := ⟨positiveLiftDimension sd i,common ▸
    (IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self i) : _ ∈ signedDimensionField sd)⟩
  let f : K := ∑ i, a i ^ 2
  let g : K := ∑ i, d i ^ 2
  have fval : (f : ℂ) = signedSquaredDimension sd := by simp [f,a,signedSquaredDimension]
  have gval : (g : ℂ) = D := by
    have eq : fusionGlobalFPDim (C:=C) ℂ = ∑ i : I, fusionFPDim ℂ i.rep ^ 2 := by
      unfold fusionGlobalFPDim
      congr 1
      ext
      simp
    simp [eq,g,d]
  have nD : D ≠ 0 := by exact_mod_cast (fusionGlobalFPDim_pos (C:=C)).ne'
  have ng : g ≠ 0 := fun hg => nD (gval.symm.trans (congrArg Subtype.val hg))
  have card : Fintype.card (K →ₐ[ℚ] ℂ) = Fintype.card I := by
    rw [Fintype.card_eq_nat_card,←Field.finSepDegree_eq_of_isAlgClosed,
      Field.finSepDegree_eq_finrank_of_isSeparable,full]
  let e : I ≃ (K →ₐ[ℚ] ℂ) := (Fintype.equivOfCardEq card).symm
  have dinj : Function.Injective (fun i j => e i (d j)) := by
    intro i j h
    apply e.injective
    apply IntermediateField.adjoin_algHom_ext ℚ
    rintro _ ⟨⟩
    have eq : e i g = e j g := by simp only [g,map_sum,map_pow,congrFun h]
    rwa [show g = (⟨D,mem_adjoin_simple_self ℚ D⟩ : K) from Subtype.ext gval] at eq
  have ainj : Function.Injective (fun i j => e i (a j)) := by
    intro i j h
    apply e.injective
    let v := IntermediateField.equivOfEq common
    have same : (e i).comp v.toAlgHom = (e j).comp v.toAlgHom := by
      apply IntermediateField.adjoin_algHom_ext ℚ
      rintro _ ⟨k,rfl⟩
      exact congrFun h k
    ext z
    obtain ⟨y,rfl⟩ := v.surjective z
    exact DFunLike.congr_fun same y
  have num := embedding_character_det_sq (fun i => e i) (signedCoefficient sd) a
    (signedCoefficient_swap_last sd) (fun i j => Subtype.ext (by
      simpa [a] using positiveLiftDimension_mul sd i j)) ainj
  let ordinary (i j k : I) : ℤ := fusionMultiplicity ℂ i.rep j.rep k.rep
  have den := embedding_character_det_sq (fun i => e i) ordinary d (fun i j k => by
    dsimp only [ordinary]
    exact_mod_cast fusionMultiplicity_swap_last i.rep j.rep k.rep (sd i).some) (fun i j => by
      apply Subtype.ext
      simpa [d,ordinary] using congrArg ((↑) : ℝ → ℂ) (fusionFPDim_simple_character.2 i j)) dinj
  have val : ((f/g : K):ℂ) = signedSquaredDimension sd / D := by rw [IntermediateField.coe_div,fval,gval]
  have int : IsIntegral ℤ (f/g) := (isIntegral_algebraMap_iff (B:=ℂ)).mp <| by
    change IsIntegral ℤ ((f/g : K):ℂ)
    rw [val]
    exact conjugate_perron_quotient sd (AlgEquiv.refl)
  obtain ⟨m,hm⟩ := codegree_norm_ratio_integer_square e full a d f g ng num den (Algebra.isIntegral_norm ℚ int)
  rw [signedSquaredDimension_eq sd (FusionCenter.simpleDoubleDualIso ℂ)] at val
  refine ⟨f/g,val,m,hm,?_⟩
  intro zero
  have normzero : Algebra.norm ℚ (f/g) = 0 := by simp [hm,zero]
  have z := (Algebra.norm_eq_zero_iff.mp normzero)
  exact div_ne_zero (FusionCenter.categoricalDimOfIso_ne_zero ℂ _) nD
    (val.symm.trans (congrArg Subtype.val z))

/-- In any numbering of the distinct conjugates of the full-degree Perron
dimension, the product of the corresponding intrinsic-to-Perron dimension
ratios is the same nonzero integral square. -/
theorem global_dimension_ratio_conjugates_square {J : Type*} [Fintype J]
    (full : Module.finrank ℚ K = Fintype.card I) (card : Fintype.card J = Fintype.card I)
    (τ : J → ℂ ≃ₐ[ℚ] ℂ) (distinct : Function.Injective (fun i => τ i D)) :
    ∃ m : ℤ, (∏ i, τ i (categoricalDimOfIso ℂ (FusionCenter.simpleDoubleDualIso (C:=C) ℂ) / D)) =
      (m : ℂ)^2 ∧ m ≠ 0 := by
  obtain ⟨x,xval,m,hm,nz⟩ := global_dimension_ratio_norm_square full
  let : Nonempty I := ⟨fusionUnitClass (C:=C) ℂ⟩
  let : FiniteDimensional ℚ K := FiniteDimensional.of_finrank_pos (full ▸ Fintype.card_pos)
  let φ (i : J) := (τ i).toAlgHom.comp (ℚ⟮D⟯).val
  have inj : Function.Injective φ := fun i j h => distinct
    (DFunLike.congr_fun h (⟨D,mem_adjoin_simple_self ℚ D⟩ : K))
  have count : Fintype.card J = Fintype.card (K →ₐ[ℚ] ℂ) := by
    rw [Fintype.card_eq_nat_card (α:= K →ₐ[ℚ] ℂ),←Field.finSepDegree_eq_of_isAlgClosed,
      Field.finSepDegree_eq_finrank_of_isSeparable,full,card]
  let e := Equiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨inj,count⟩)
  have norm := (e.prod_comp (fun f => f x)).trans (Algebra.norm_eq_prod_embeddings ℚ ℂ x).symm
  change (∏ i, τ i (x : ℂ)) = ((Algebra.norm ℚ x : ℚ) : ℂ) at norm
  exact ⟨m,by simpa only [xval,hm,Rat.cast_pow,Rat.cast_intCast] using norm,nz⟩

end CatLib
