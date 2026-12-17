/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 18:25:24 +08:00
-/
module

public import CatLib.Classification.RankFour.QuarticExceptional
public import CatLib.FusionCategory.Sphericalization.GaloisComparison

/-! # Signed order moments of the quartic ratio in §3.5 -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour
open CategoryTheory SelfDualSphericalization
open scoped IntermediateField Classical
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C) {v w : ℝ}

local notation "E" => signedSquaredDimension sd
local notation "D" => fusionGlobalFPDim (C:=C) ℂ
local notation "Orbit" => QuarticReciprocalOrbit D E (signedDimensionField sd) v w

omit e in
/-- Equation (3.4) puts the smallest ratio at the chosen embedding of
the two reciprocal spectra, even when the signed dimension is translated. -/
theorem QuarticReciprocalOrbit.ratio_least (A : Orbit) (i : Fin 4) : A.α 0 ≤ A.α i := by
  have cmp := sphericalization_galois_ratio_le sd A.γ (A.τ i)
  have s₀ : A.γ E=(A.q 0:ℂ)⁻¹ := (A.idτ _).symm.trans (A.signed 0)
  have p₀ : (D:ℂ)=(A.p 0:ℂ)⁻¹ := (A.idτ _).symm.trans (A.perron 0)
  change (A.γ E / A.τ i (A.γ E)).re ≤ ((D:ℂ)/ A.τ i (D:ℂ)).re at cmp
  rw [A.signed i,A.perron i,s₀,p₀] at cmp
  simp only [inv_div_inv,←Complex.ofReal_div,Complex.ofReal_re] at cmp
  have c := (div_le_div_iff₀ (A.qp 0) (A.pp 0)).mp cmp
  have g : A.q i*A.q 0>0 := mul_pos (A.qp i) (A.qp 0)
  apply le_of_mul_le_mul_right (a:=A.q i*A.q 0) _ g
  rw [A.ratio 0,A.ratio i] at c
  linarith only [c]

omit e in
theorem QuarticReciprocalOrbit.embedding_ratio (A : Orbit) (i : Fin 4) :
    A.τ i (A.γ E/(D:ℂ))=(A.α i:ℂ) := by
  rw [map_div₀,A.signed,A.perron,inv_div_inv,A.ratio]
  simp [show (A.q i:ℂ)≠0 by exact_mod_cast (A.qp i).ne']

include e in
/-- Every weighted power sum is the trace of an element of the signed
order. This supplies the two integer moments in (3.10) for an actual category. -/
theorem QuarticReciprocalOrbit.moment_integer (A : Orbit) (n : ℕ) :
    ∃ m : ℤ, ∑ i,A.q i*(A.α i)^n=(m:ℝ) := by
  let x := A.γ E/(D:ℂ)
  have xm : x∈signedOrder sd :=
    conjugate_quotient_mem_signedOrder sd A.γ (AlgEquiv.refl : ℂ ≃ₐ[ℚ] ℂ)
  have prod := (signedOrder sd).mul_mem ((signedOrder sd).pow_mem xm n) (signed_codegree_unit_mem sd A.γ)
  obtain ⟨m,eq⟩ := unit_column_integer sd A.τ (columns_of_distinct_perron sd e A.τ A.dist) prod
  have ne : E≠0 := by
    intro zero
    have h := A.signed 0
    simp [zero] at h
    exact (A.qp 0).ne (by exact_mod_cast h)
  have cancel : x^n*(E/A.γ E)/E=x^n/A.γ E := by field_simp
  change (∑ i,A.τ i (x^n*(E/A.γ E)/E))=(m:ℂ) at eq
  rw [cancel] at eq
  simp only [map_div₀,map_pow,x,A.embedding_ratio sd,A.signed,div_inv_eq_mul,←Complex.ofReal_pow,
    ←Complex.ofReal_mul,←Complex.ofReal_sum] at eq
  exact ⟨m,by simpa only [mul_comm] using (show ∑ i,(A.α i)^n*A.q i=(m:ℝ) by exact_mod_cast eq)⟩

omit e in
private theorem orbit_commutes (A : Orbit) (σ : ℂ ≃ₐ[ℚ] ℂ) (i : Fin 4)
    (z : signedDimensionField sd) : A.τ i (σ (z:ℂ))=σ (A.τ i z) := by
  have start : A.ρ (A.τ i) 0=i := A.dist (by simpa only [A.idτ] using A.move (A.τ i) 0 ⟨_,perron_mem_signedDimensionField sd⟩)
  have init : σ (z:ℂ)=A.τ (A.ρ σ 0) z := by rw [A.move,A.idτ]
  have commute : A.ρ (A.τ i) (A.ρ σ 0)=A.ρ σ i := (Equiv.congr_fun (A.comm (A.τ i) σ).eq 0).trans (congrArg (A.ρ σ) start)
  rw [init,←A.move,←A.move,commute]

include e in
/-- The discriminant of the power basis divided by the signed codegree norm
is a rational square. This only uses orthogonality and change of rational basis. -/
theorem QuarticReciprocalOrbit.rational_index_square (A : Orbit)
    (degree : Module.finrank ℚ ℚ⟮(D:ℂ)⟯=4) :
    ∃ r : ℚ, (((Matrix.vandermonde A.α).det^2 * ∏ i,A.q i : ℝ):ℂ)=(r:ℂ)^2 := by
  classical
  let K := signedDimensionField sd
  have rank : Fintype.card (SimpleClass C)=4 := (Fintype.card_congr e).symm.trans (Fintype.card_fin _)
  have full := signedDimensionField_eq_perron sd (degree.trans rank.symm)
  have kd : Module.finrank ℚ K=4 := (congrArg (fun L : IntermediateField ℚ ℂ => Module.finrank ℚ L) full).trans degree
  let : FiniteDimensional ℚ K := FiniteDimensional.of_finrank_pos (kd ▸ by decide)
  let : IsGalois ℚ K := (signed_quartic_field_abelian sd rank degree).1
  let a (j : Fin 4) := A.γ (positiveLiftDimension sd (e j))
  let b (j : Fin 4) := (A.γ E/(D:ℂ))^j.val
  have mem (γ : ℂ ≃ₐ[ℚ] ℂ) (z : K) : γ (z:ℂ)∈K := (AlgEquiv.restrictNormal_commutes γ K z) ▸
    ((AlgEquiv.restrictNormalHom (F:=ℚ) (K₁:=ℂ) K γ) z).property
  have ma (j) : a j∈K := mem A.γ ⟨_,IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self (e j))⟩
  have mb (j : Fin 4) : b j∈K := by
    dsimp only [b]
    exact K.pow_mem (K.div_mem A.signed_mem (perron_mem_signedDimensionField sd)) j.val
  have different : Function.Injective (fun i => A.τ i ∘ a) := by
    intro i j h
    apply A.dist
    have agree : (A.τ i).toAlgHom.comp K.val=(A.τ j).toAlgHom.comp K.val := by
      apply IntermediateField.adjoin_algHom_ext ℚ
      rintro _ ⟨k,rfl⟩
      have z : positiveLiftDimension sd k∈K := IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self k)
      have eq := congrFun h (e.symm k)
      simp only [Function.comp_apply,a,e.apply_symm_apply] at eq
      rw [orbit_commutes sd A A.γ i ⟨_,z⟩,orbit_commutes sd A A.γ j ⟨_,z⟩] at eq
      exact A.γ.injective eq
    exact DFunLike.congr_fun agree ⟨_,perron_mem_signedDimensionField sd⟩
  have mult (i j) : a i*a j=∑ k,(signedTensor sd e i j k:ℂ)*a k := by
    have mul := (positiveLiftDimension_mul sd (e i) (e j)).trans (e.sum_comp _).symm
    simpa [a,signedTensor] using congrArg A.γ mul
  have sum : ∑ j,(a j)^2=A.γ E := by
    simp only [a,←map_pow,←map_sum]
    exact congrArg A.γ (e.sum_comp (fun i => positiveLiftDimension sd i^2))
  have nE : A.γ E≠0 := by
    intro h
    have v := A.signed 0
    simp [h] at v
    exact (A.qp 0).ne (by exact_mod_cast v)
  obtain ⟨_,den⟩ := tensor_charpoly_of_rows _ a (fun i j k => signedCoefficient_swap_last sd (e i) (e j) (e k))
    mult A.τ different (sum.trans_ne nE)
  rw [sum] at den
  let φ (i : Fin 4) := (A.τ i).toAlgHom.comp K.val
  let f : K := ⟨A.γ E,A.signed_mem⟩
  have nf : f ≠ 0 := fun h => nE (congrArg Subtype.val h)
  obtain ⟨r,ratio⟩ := embedding_discriminant_ratio_square φ (kd.trans (Fintype.card_fin _).symm)
    (fun j => (⟨b j, mb j⟩ : K)) (fun j => (⟨a j, ma j⟩ : K)) f nf den
  have num : Matrix.of (fun i j => A.τ i (b j))=Complex.ofRealHom.mapMatrix (Matrix.vandermonde A.α) := by
    ext i j
    simp [b,Matrix.vandermonde_apply,A.embedding_ratio sd]
  change (Matrix.of (fun i j => A.τ i (b j))).det^2 / (∏ i, A.τ i (A.γ E)) = (r:ℂ)^2 at ratio
  rw [num,←Complex.ofRealHom.map_det] at ratio
  simp only [A.signed,Finset.prod_inv_distrib,div_inv_eq_mul] at ratio
  exact ⟨r,by simpa only [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_prod,
    Complex.ofRealHom_eq_coe] using ratio⟩

omit e in
/-- The product of the four ordinary codegrees is a positive rational integer. -/
theorem QuarticReciprocalOrbit.ordinary_norm_integer (A : Orbit) :
    ∃ n : ℤ, (n:ℝ)*(∏ i,A.p i)=1 := by
  let z : ℂ := ∏ i,A.τ i (D:ℂ)
  have int : IsIntegral ℤ (D:ℂ) := (DualPairCover.globalFPDim_integral C).map Complex.ofRealHom.toIntAlgHom
  have fixed (σ : ℂ ≃ₐ[ℚ] ℂ) : σ z=z := by
    simp only [z,map_prod,←A.move σ _ ⟨_,perron_mem_signedDimensionField sd⟩]
    exact Equiv.prod_comp (A.ρ σ) fun i => A.τ i (D:ℂ)
  obtain ⟨n,hn⟩ := integer_of_fixed_complex (IsIntegral.prod _ fun i _ => int.map ((A.τ i).toAlgHom.restrictScalars ℤ)) fixed
  change (n:ℂ)=∏ i,A.τ i (D:ℂ) at hn
  simp only [A.perron,Finset.prod_inv_distrib,←Complex.ofReal_prod,←Complex.ofReal_inv] at hn
  have h : (n:ℝ)=(∏ i,A.p i)⁻¹ := by exact_mod_cast hn
  exact ⟨n,by rw [h,inv_mul_cancel₀ (Finset.prod_ne_zero_iff.mpr fun i _ => (A.pp i).ne')]⟩

end CatLib.RankFour
