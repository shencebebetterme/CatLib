/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 20:19:47 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.DualPairSignedCodegrees
public import CatLib.Classification.RankFour.DualPairRow
public import CatLib.Classification.RankThree.Quadratic.QuadraticEmbeddings

/-! # Ordinary and signed two-coordinate characters of the actual category -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CatLib CatLib.FusionCenter IntermediateField
open scoped Classical IntermediateField
namespace CatLib.RankFour.DualPairCover
set_option backward.isDefEq.respectTransparency false
variable (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
variable (x : Fin 4 ≃ SimpleClass C) (u : x 0 = fusionUnitClass ℂ)
    (dual : ∀ i, fusionDualClass ℂ (x i) = x (pairDual i))

include u dual

/-- The integers of the ordinary dual-pair presentation, which are all
nonnegative since they are Hom multiplicities. -/
theorem exists_ordinary_form :
    ∃ O : PairForm, ∀ i j k, (categoryTable ℂ x i j k : ℤ) = O.table i j k := by
  let t := categoryTable ℂ x
  let a := t 1 1 1
  let b := t 1 1 2
  let c := t 1 2 2
  let d := t 1 2 3
  let e := t 2 2 2
  let f := t 2 2 3
  have tab : t = dualPairTable a b c d e f := category_dualPair_normal_form ℂ x u dual
  have tabZ (i j k : Fin 4) : (t i j k : ℤ) = dualPairTable (a:ℤ) b c d e f i j k := by
    have h := congrFun (congrFun (congrFun tab i) j) k
    rw [h]; fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl
  refine ⟨⟨a,b,c,d,e,f,(dualPair_associative_iff ..).mp ?_⟩,tabZ⟩
  intro i j k l
  simp only [← tabZ,← Nat.cast_mul,←Nat.cast_sum]
  exact congrArg ((↑):ℕ → ℤ) ((categoryTable_laws ℂ x).assoc i j k l)

/-- The Perron character and its field in the ordinary presentation. -/
theorem ordinary_coordinates (O : PairForm) (tab : ∀ i j k, (categoryTable ℂ x i j k : ℤ)=O.table i j k) :
    ∃ v w : ℝ, 0 < v ∧ 0 < w ∧ O.Row v w ∧
      fusionGlobalFPDim (C := C) ℂ = 1+v^2+2*w^2 ∧
      (∀ i, fusionFPDim ℂ (x i).rep = ![1,v,w,w] i) := by
  let t := categoryTable ℂ x
  obtain ⟨χ,hχ⟩ := exists_positive_grothendieck_character (C := C)
  let h (i : Fin 4) := χ (GrothendieckRing.of (x i).rep)
  have mult (i j) : h i*h j = ∑ k, (t i j k : ℝ)*h k := by
    dsimp only [h,t]
    rw [← map_mul,categoryTable_grothendieck_mul ℂ x]
    simp [zsmul_eq_mul]
  have unit : h 0=1 := by simp [h,u,GrothendieckRing.of_iso (fusionUnitClassRepIso (C := C) ℂ),GrothendieckRing.of_unit]
  have pair : h 3 = h 2 := by
    let i := x 2
    have e : (fusionDualClass ℂ i).rep ≅ (i.repᘁ : C) := @SimpleClass.repOfIso _ _ _ _ (simple_rightDual ℂ _)
    have eq := (congrArg χ (GrothendieckRing.of_iso e)).trans (ModularDimension.character_rightDual χ hχ i.rep)
    change χ (GrothendieckRing.of (fusionDualClass ℂ (x 2)).rep) = h 2 at eq
    rwa [dual] at eq
  have val : h = ![1,h 1,h 2,h 2] := by funext i; fin_cases i <;> first | exact unit | rfl | exact pair
  refine ⟨h 1,h 2,hχ _,hχ _,?_,?_,?_⟩
  · intro i j
    have coeff (i j k) : (t i j k : ℝ) = O.table i j k := by
      rw [show (t i j k:ℝ)=((t i j k:ℤ):ℝ) by norm_cast, tab]
      exact dualPairTable_intCast .. 
    simpa only [← val,← coeff] using mult i j
  · rw [ModularDimension.globalFPDim_of_character χ hχ, ← x.sum_comp]
    change ∑ i : Fin 4,h i^2 = _
    simp only [Fin.sum_univ_four,unit,pair]; ring
  · have dc : t.DimensionCharacter h := ⟨fun i => hχ _,mult⟩
    intro i
    rw [← categoryTable_fpDim ℂ x i, dc.fpDim_eq,←val]

/-- The conjugate character of a signed real row remains on the same table. -/
theorem signed_coordinates (P : PairForm)
    (tab : ∀ i j k, signedCoefficient C (x i) (x j) (x k) = P.table i j k) :
    P.Row (dimension C (x 1)) (dimension C (x 2)) := by
  have eq := dimension_row C x u dual
  intro i j
  rw [← eq]
  have mult := dimension_character C (x i) (x j)
  rw [← x.sum_comp] at mult
  simpa only [tab,dualPairTable_intCast,PairForm.table, Int.cast_id] using mult

/-- The dual-invariant ordinary values generate the same quadratic field as
the signed dimensions when there is no spherical pivot. -/
theorem ordinary_field_eq (none : ¬AdmitsSphericalStructure C) (O : PairForm)
    {v w : ℝ} (row : O.Row v w) (Dval : fusionGlobalFPDim (C := C) ℂ = 1+v^2+2*w^2) :
    adjoin ℚ {(v:ℂ),(w:ℂ)} = adjoin ℚ {dimension C (x 1),dimension C (x 2)} := by
  let D := (fusionGlobalFPDim (C := C) ℂ : ℂ)
  let K := adjoin ℚ {(v:ℂ),(w:ℂ)}
  have h := dimensionField_eq_quadratic C x u dual none
  have hr := O.map_row Complex.ofRealHom row
  obtain ⟨fin,bd⟩ := dualPair_character_field O.a O.b O.c O.d O.e O.f _ _ hr
  let : FiniteDimensional ℚ K := fin
  have vm : (v:ℂ) ∈ K := subset_adjoin ℚ _ (by simp)
  have wm : (w:ℂ) ∈ K := subset_adjoin ℚ _ (by simp)
  have inK : D ∈ K := by
    change ((fusionGlobalFPDim (C := C) ℂ:ℝ):ℂ) ∈ K
    rw [Dval]
    push_cast
    exact K.add_mem (K.add_mem K.one_mem (K.pow_mem vm 2)) (K.mul_mem (K.natCast_mem 2) (K.pow_mem wm 2))
  have sub : ℚ⟮D⟯ ≤ K := adjoin_simple_le_iff.mpr inK
  rw [h.1]
  apply (IntermediateField.eq_of_le_of_finrank_le sub _).symm
  have two : Module.finrank ℚ ℚ⟮D⟯=2 := h.1 ▸ h.2
  exact bd.trans_eq two.symm


omit u dual in
/-- The repeated ordinary codegree cannot exceed the global Perron dimension.
This uses the nonreal character itself in the Perron bound on each basis entry. -/
theorem pairCodegree_le_globalFPDim (O : PairForm)
    (tab : ∀ i j k, (categoryTable ℂ x i j k : ℤ)=O.table i j k) :
    (O.g:ℝ) ≤ fusionGlobalFPDim (C := C) ℂ := by
  let N := categoryTable ℂ x
  let s (i j k : Fin 4) : ℤ := N i j k
  obtain ⟨χ,hχ⟩ := exists_positive_grothendieck_character (C := C)
  let d (i : Fin 4) := χ (GrothendieckRing.of (x i).rep)
  have pos (i) : 0 < d i := hχ _
  have mult (i j) : d i*d j = ∑ k, (N i j k : ℝ)*d k := by
    dsimp [d,N]; rw [←map_mul,categoryTable_grothendieck_mul ℂ x]; simp [zsmul_eq_mul]
  obtain ⟨z,_,row,code⟩ := nonreal_character_pair O.associative
  let ρ : Fin 4 → ℂ := ![1,(O.c:ℂ)-O.d,z,star z]
  have ch (i j) : ρ i*ρ j = ∑ k, (s i j k : ℂ)*ρ k := by
    have cast (k) : (s i j k : ℂ) = O.table i j k := by
      dsimp only [s,N]
      rw [tab,PairForm.table,dualPairTable_intCast]
      simp
    simpa only [cast] using row i j
  have bound (i) : ‖ρ i‖ ≤ d i := SignedDimension.norm_le N s d
    (fun i j k => abs_of_nonneg (Int.natCast_nonneg _)|>.le) pos mult ρ ⟨0,by simp [ρ]⟩ ch i
  have mass : (O.g:ℝ) = ∑ i, ‖ρ i‖^2 := by
    have eq : (∑ i, ρ i*star (ρ i))=(O.g:ℂ) := code
    have term (i) : ρ i*star (ρ i) = ((‖ρ i‖^2 : ℝ):ℂ) := by
      rw [← Complex.normSq_eq_norm_sq]
      exact Complex.mul_conj (ρ i)
    simp_rw [term] at eq
    exact_mod_cast eq.symm
  rw [mass,ModularDimension.globalFPDim_of_character χ hχ,←x.sum_comp]
  exact Finset.sum_le_sum fun i _ => by
    change ‖ρ i‖^2 ≤ (d i)^2
    exact pow_le_pow_left₀ (norm_nonneg _) (bound i) _

/-- The four basis dimensions are at least one. -/
theorem four_le_globalFPDim : 4 ≤ fusionGlobalFPDim (C := C) ℂ := by
  obtain ⟨O,tab⟩ := exists_ordinary_form C x u dual
  obtain ⟨v,w,_,_,_,eq,vals⟩ := ordinary_coordinates C x u dual O tab
  let B := fusionBasedRingData (C := C) ℂ
  have hb := (fusionBasedRingData_isFusion (C := C) ℂ).2
  have ge (i : Fin 4) : 1 ≤ fusionFPDim ℂ (x i).rep := by
    rw [fusionFPDim_eq_basedRing, fusionObjectClass_rep]
    exact (B.toPositiveBasis.fpDim_basis_integral_conjugates hb (B.isTransitive_of_unital hb) (x i)).2.1
  have vv := ge 1
  have ww := ge 2
  rw [vals] at vv ww
  change 1 ≤ v at vv
  change 1 ≤ w at ww
  rw [eq]
  nlinarith only [vv,ww,sq_nonneg (v-1),sq_nonneg (w-1)]

end CatLib.RankFour.DualPairCover
