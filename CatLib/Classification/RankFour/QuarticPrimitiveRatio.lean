/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 18:39:13 +08:00
-/
module

public import CatLib.Classification.RankFour.QuarticRatioStabilizer
public import CatLib.Classification.RankFour.QuarticFibonacciSubring
public import CatLib.Classification.RankTwo.ClosedSquare
public import CatLib.Classification.RankFour.CubicInducedUnit
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import CatLib.FusionCategory.Sphericalization.GaloisComparison

/-! # The fixed-ratio obstruction in the quartic field

Section 3.5 of Dong–Palcoux–Plessis uses equality in the Galois
comparison. Simple classes attaining the Frobenius–Perron bound are closed
under taking simple summands of products. If the resulting subring is
Fibonacci, the induced-unit column then determines the conjugate of the
remaining generator.
-/
@[expose] public section
noncomputable section
namespace CatLib.RankFour.QuarticPrimitive
open CategoryTheory CategoryTheory.MonoidalCategory CatLib.SelfDualSphericalization
open scoped IntermediateField Classical Matrix CatLib.SelfDualSphericalization.Cover
open FusionCenter CharacterProjector InducedUnit
attribute [local instance] centerRigid fusionCategory_center
set_option backward.isDefEq.respectTransparency false

/-- The absolute-value saturation set of a signed character is closed
under the ordinary multiplication table. -/
theorem saturated_summands {I : Type*} [Fintype I]
    (N : I → I → I → ℕ) (T : I → I → I → ℤ) (d x : I → ℝ)
    (dom : ∀ i j k, |T i j k| ≤ (N i j k : ℤ)) (bound : ∀ i, |x i|≤d i)
    (ordinary : ∀ i j, d i*d j=∑ k,(N i j k:ℝ)*d k)
    (signed : ∀ i j, x i*x j=∑ k,(T i j k:ℝ)*x k)
    {i j k : I} (si : |x i|=d i) (sj : |x j|=d j) (summand : 0<N i j k) :
    |x k|=d k := by
  have lower : d i*d j ≤ ∑ l,(N i j l:ℝ)*|x l| := calc
    _ = |∑ l,(T i j l:ℝ)*x l| := by rw [←signed,abs_mul,si,sj]
    _ ≤ ∑ l,|(T i j l:ℝ)*x l| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := Finset.sum_le_sum fun l _ => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast dom i j l) (abs_nonneg _)
  have le l : (N i j l:ℝ)*|x l|≤(N i j l:ℝ)*d l :=
    mul_le_mul_of_nonneg_left (bound l) (Nat.cast_nonneg _)
  have eq := Finset.sum_eq_sum_iff_of_le (s:=Finset.univ) (fun l _ => le l)
  exact mul_left_cancel₀ (by exact_mod_cast summand.ne')
    (eq.mp ((Finset.sum_le_sum fun l _ => le l).antisymm ((ordinary i j) ▸ lower)) k (Finset.mem_univ _))

/-- If the Perron ratio is 1+φ and its conjugate is its inverse, the
automorphism sends φ to 1−φ and fixes x². Comparing the two conjugates
of x² = 1+(a+bφ)x forces b=0. -/
theorem fibonacci_column_square {φ x : ℝ} (pos : 0<φ) (xp : 0<x)
    (fib : φ^2=1+φ) (a b : ℕ) (square : x^2=1+(a+b*φ)*x)
    (D : ℂ) (dim : D=(1+(φ:ℂ)^2)*(1+(x:ℂ)^2)) (τ : ℂ ≃ₐ[ℚ] ℂ)
    (column : D/τ D=1+(φ:ℂ)) (inverse : τ (D/τ D)=(D/τ D)⁻¹) :
    b=0 := by
  have fc : (φ:ℂ)^2=1+(φ:ℂ) := by exact_mod_cast fib
  have xc : (x:ℂ)^2=1+((a:ℂ)+b*(φ:ℂ))*(x:ℂ) := by exact_mod_cast square
  have xn : (x:ℂ)≠0 := by exact_mod_cast xp.ne'
  have fn : 1+(φ:ℂ)≠0 := by exact_mod_cast (show (1:ℝ)+φ≠0 by positivity)
  have dn : D≠0 := by rw [dim]; exact_mod_cast (show (1+φ^2)*(1+x^2)≠0 by positivity)
  have moved : τ (φ:ℂ)=1-(φ:ℂ) := by
    rw [column,map_add,map_one] at inverse
    have prod : (1+τ (φ:ℂ))*(1+(φ:ℂ))=1 := by rw [inverse,inv_mul_cancel₀ fn]
    have eq : (τ (φ:ℂ)-(1-(φ:ℂ)))*(1+(φ:ℂ))=0 := by linear_combination prod+fc
    exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right fn)
  have changeD := (div_eq_iff ((_root_.map_ne_zero τ).mpr dn)).mp column
  rw [dim,map_mul,map_add,map_one,map_pow,moved,map_add,map_one,map_pow] at changeD
  have coeff : (1+(φ:ℂ))*(1+(1-(φ:ℂ))^2)=1+(φ:ℂ)^2 := by
    linear_combination ((φ:ℂ)-1)*fc
  have xs : τ (x:ℂ)^2=(x:ℂ)^2 := by
    have eq : (1+(φ:ℂ)^2)*(τ (x:ℂ)^2-(x:ℂ)^2)=0 := by
      linear_combination -changeD-(1+τ (x:ℂ)^2)*coeff
    exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (by exact_mod_cast (show 1+φ^2≠0 by positivity)))
  have star := congrArg τ xc
  simp only [map_pow,map_add,map_natCast,map_mul,map_one,moved,xs] at star
  rcases (sq_eq_sq_iff_eq_or_eq_neg.mp xs) with sx|sx
  · rw [sx] at star
    have eq : ((b:ℂ)*(2*(φ:ℂ)-1))*(x:ℂ)=0 := by linear_combination star-xc
    have large : 1<φ := by
      by_contra! small
      nlinarith only [fib,pos,mul_nonpos_of_nonneg_of_nonpos pos.le (sub_nonpos.mpr small)]
    have nz : 2*(φ:ℂ)-1≠0 := by exact_mod_cast (show 2*φ-1≠0 by linarith)
    exact_mod_cast (mul_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right xn)).resolve_right nz
  · rw [sx] at star
    have eq : ((2:ℂ)*a+b)*(x:ℂ)=0 := by linear_combination star-xc
    have zero : (2:ℕ)*a+b=0 := by exact_mod_cast (mul_eq_zero.mp eq).resolve_right xn
    omega

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
abbrev dim (e : Fin 4 ≃ SimpleClass C) (i : Fin 4) := fusionFPDim ℂ (e i).rep

theorem dim_character (e : Fin 4 ≃ SimpleClass C) : (categoryTable ℂ e).DimensionCharacter (dim e) := by
  obtain ⟨d,h⟩ := (categoryTable_laws ℂ e).exists_dimensionCharacter
  have eq : d=dim e := funext fun i => (h.fpDim_eq i).symm.trans (categoryTable_fpDim ℂ e i)
  exact eq ▸ h

omit [Fintype (SimpleClass C)] in
theorem dim_sum (e : Fin 4 ≃ SimpleClass C) : (∑ i,dim e i^2)=fusionGlobalFPDim (C:=C) ℂ := by
  rw [←categoryTable_globalFPDim ℂ e,FusionTable.globalFPDim]
  simp only [categoryTable_fpDim,dim]

theorem dim_unit (e : Fin 4 ≃ SimpleClass C) (hu : e 0=fusionUnitClass ℂ) : dim e 0=1 := by
  obtain ⟨f,pos⟩ := exists_positive_grothendieck_character (C:=C)
  have char : (categoryTable ℂ e).DimensionCharacter (fun i=>f (GrothendieckRing.of (e i).rep)) := by
    refine ⟨fun i=>pos _,fun i j => ?_⟩
    rw [←map_mul,←GrothendieckRing.of_tensor,GrothendieckRing.of_eq_sum_simples ℂ,←e.sum_comp]
    simp [categoryTable,fusionMultiplicity,zsmul_eq_mul]
  rw [←(char.unique (dim_character e))]; dsimp only
  rw [hu,GrothendieckRing.of_iso (fusionUnitClassRepIso ℂ),
     GrothendieckRing.of_unit,map_one]

/-- The four FP dimensions are rationally independent when their four
conjugate rows have distinct squared norms. -/
theorem dim_independent (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (τ : Fin 4 → (ℂ ≃ₐ[ℚ] ℂ)) (dist : Function.Injective (fun j => τ j (fusionGlobalFPDim (C:=C) ℂ:ℂ))) :
    LinearIndependent ℚ (fun i : Fin 4 => (dim e i:ℂ)) := by
  let d (i : Fin 4) : ℂ := dim e i
  have norm : ∑ i,d i^2=(fusionGlobalFPDim (C:=C) ℂ:ℂ) := by dsimp only [d]; exact_mod_cast dim_sum e
  have sep : Function.Injective (fun j=>τ j ∘ d) := by
    intro i j eq
    apply dist
    change τ i _=τ j _
    rw [←norm,map_sum,map_sum]
    exact Finset.sum_congr rfl fun k _ => by simpa only [map_pow,Function.comp_apply] using congrArg (·^2) (congrFun eq k)
  have non : ∑ i,d i^2≠0 := norm.trans_ne (by exact_mod_cast (fusionGlobalFPDim_pos (C:=C)).ne')
  have sym (i j k) : ordinaryTensor e i j k=ordinaryTensor e i k j :=
    congrArg Nat.cast (fusionMultiplicity_swap_last _ _ _ (sd (e i)).some)
  have mul (i j) : d i*d j=∑ k,(ordinaryTensor e i j k:ℂ)*d k := by
    dsimp only [d,ordinaryTensor]; exact_mod_cast (dim_character e).map_mul i j
  let M := Matrix.of (fun i j => τ i (d j))
  have det : M.det≠0 := by
    intro zero
    have h := (tensor_charpoly_of_rows (ordinaryTensor e) d sym mul τ sep non).2
    change M.det^2=_ at h
    rw [zero,zero_pow (by decide : 2≠0)] at h
    exact (Finset.prod_ne_zero_iff.mpr (fun i _ => (_root_.map_ne_zero (τ i)).mpr non)) h.symm
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have ker : M *ᵥ (fun j=>(c j:ℂ))=0 := by
    funext j
    change (∑ k,τ j (d k)*(c k:ℂ))=0
    have h : (∑ k,(c k:ℂ)*d k)=0 := by simpa only [d,Rat.smul_def] using hc
    simpa only [map_sum,map_mul,map_ratCast,map_zero,mul_comm] using congrArg (τ j) h
  have eq := congrFun (Matrix.eq_zero_of_mulVec_eq_zero det ker) i
  change (c i:ℂ)=0 at eq
  exact_mod_cast eq

abbrev signedValue (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C) (γ : ℂ ≃ₐ[ℚ] ℂ)
    (i : Fin 4) : ℝ := (γ (positiveLiftDimension sd (e i))).re

theorem signedValue_eq (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C) (γ : ℂ ≃ₐ[ℚ] ℂ) (i : Fin 4) :
    (signedValue sd e γ i:ℂ)=γ (positiveLiftDimension sd (e i)) := by
  let : Fintype (SimpleClass (Cover sd)) := Fintype.ofEquiv (Bool × SimpleClass C) (simpleClasses sd)
  have r := sphericalDimension_galois_real (coverPivotal sd) (coverPivotal_spherical sd) γ
    ((simpleClasses sd (false,e i)).rep)
  rw [dimension_signed_simple] at r
  exact Complex.conj_eq_iff_re.mp r

theorem signedValue_character (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C) (hu : e 0=fusionUnitClass ℂ)
    (γ : ℂ ≃ₐ[ℚ] ℂ) :
    (Parameters.read (signedTensor sd e)).IsCharacter (fun i=>(signedValue sd e γ i:ℂ)) := by
  constructor
  · change (signedValue sd e γ 0:ℂ)=1
    rw [signedValue_eq,hu,positiveLiftDimension_unit,map_one]
  · intro i j
    rw [read_signedTensor sd e hu]
    simp only [signedValue_eq]
    have h := positiveLiftDimension_mul sd (e i) (e j)
    rw [←e.sum_comp] at h
    simpa [signedTensor] using congrArg γ h

theorem signedValue_bound (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C) (hu : e 0=fusionUnitClass ℂ)
    (γ : ℂ ≃ₐ[ℚ] ℂ) (i : Fin 4) : |signedValue sd e γ i|≤dim e i := by
  have h := signedValue_character sd e hu γ
  have hm := h.2
  rw [read_signedTensor sd e hu] at hm
  have b := SignedDimension.norm_le (categoryTable ℂ e) (signedTensor sd e) (dim e)
    (fun i j k => (signedCoefficient_bounds sd (e i) (e j) (e k)).1)
    (dim_character e).positive (dim_character e).map_mul _ ⟨0,h.1.trans_ne one_ne_zero⟩ hm i
  simpa only [Complex.norm_real,Real.norm_eq_abs] using b

/-- The common Galois column in (3.4) has coefficient one at the unit.
If its two evaluated dimensions agree, all ordinary constituents of its
restriction attain the absolute signed dimension bound. -/
theorem saturated_column (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C) (hu : e 0=fusionUnitClass ℂ)
    (γ τ : ℂ ≃ₐ[ℚ] ℂ)
    (same : γ (signedSquaredDimension sd)/τ (γ (signedSquaredDimension sd))=
      (fusionGlobalFPDim (C:=C) ℂ:ℂ) / τ (fusionGlobalFPDim (C:=C) ℂ:ℂ)) :
    ∃ w : Fin 4 → ℕ, w 0=1 ∧
      (∑ i,(w i:ℂ)*(dim e i:ℂ))=(fusionGlobalFPDim (C:=C) ℂ:ℂ)/τ (fusionGlobalFPDim (C:=C) ℂ:ℂ) ∧
      ∀ i, 0<w i → |signedValue sd e γ i|=dim e i := by
  let : Fintype (SimpleClass (Cover sd)) := Fintype.ofEquiv (Bool × SimpleClass C) (simpleClasses sd)
  let : Finite (SimpleClass (Center (Cover sd))) := FiniteAbelianCategory.finite_simples (k:=ℂ)
  let := Fintype.ofFinite (SimpleClass (Center (Cover sd)))
  let : Simple (𝟙_ (Cover sd)) := FusionCategory.simpleUnit ℂ
  let p := coverPivotal sd
  obtain ⟨B,_,col⟩ := exists_galois_column p (coverPivotal_spherical sd)
    (fun i => cover_selfDual sd i.rep) τ.toRingEquiv
  let m (b : Bool) (i : Fin 4) := restrictionCoeff ℂ (Center.forget (Cover sd)) (simpleClasses sd (b,e i)) B.1
  have mult : Module.finrank ℂ (B.1.rep.1 ⟶ 𝟙_ (Cover sd))=1 := by
    have h := (InducedUnit.multiplicities p (SelfDualSphericalization.coverFusionMultiplicity_comm sd)).2 B.1
    simp only [B.2,ite_true] at h
    exact (adjointHomLinearEquiv ℂ (inductionAdjunction (C:=Cover sd) ℂ).2 B.1.rep
      (𝟙_ (Cover sd))).finrank_eq.symm.trans h
  have u : m false 0=1 := by
    let iso := signedObjectIso sd false (e 0) ≪≫ eqToIso (congrArg (positive sd) hu) ≪≫ positiveUnitIso sd
    exact (Linear.homCongr ℂ iso (Iso.refl _)).finrank_eq.trans
      ((simple_hom_finrank_swap ℂ (𝟙_ (Cover sd)) B.1.rep.1).trans mult)
  have nu : m true 0=0 := by
    have h := unit_sign_restriction_disjoint sd B.1
    rw [←hu] at h
    change m true 0*m false 0=0 at h
    simpa [u] using h
  let w i := m false i+m true i
  let s i := (m false i:ℤ)-m true i
  let x := signedValue sd e γ
  have column (odd : Bool) (r : Fin 4 → ℂ)
      (char : (Parameters.read (if odd then signedTensor sd e else ordinaryTensor e)).IsCharacter r) :
      (∑ i,(if odd then (s i:ℂ) else (w i:ℂ))*r i) =
        (∑ i,r i^2)/τ (∑ i,r i^2) := by
    have tab : (Parameters.read (if odd then signedTensor sd e else ordinaryTensor e)).tensor=
        if odd then signedTensor sd e else ordinaryTensor e := by
      cases odd
      · exact read_ordinaryTensor sd e hu
      · exact read_signedTensor sd e hu
    obtain ⟨χ,ev,deg⟩ := cubic_cover_row sd e hu odd _ tab r char
    have h := col χ
    rw [deg,map_mul,map_ofNat,mul_div_mul_left _ _ (two_ne_zero : (2:ℂ)≠0)] at h
    change χ _=(∑ i,r i^2)/τ (∑ i,r i^2) at h
    rw [←h,GrothendieckRing.of_eq_sum_simples ℂ B.1.rep.1,map_sum,←(simpleClasses sd).sum_comp,
      Fintype.sum_prod_type,Fintype.sum_bool,←Finset.sum_add_distrib,←e.sum_comp]
    apply Finset.sum_congr rfl
    intro i _
    simp only [zsmul_eq_mul,map_mul,map_intCast,ev]
    change _=(m true i:ℂ)*((if odd && true then -1 else 1)*r i)+
      (m false i:ℂ)*((if odd && false then -1 else 1)*r i)
    cases odd <;> simp [s,w] <;> ring
  have ord : (Parameters.read (ordinaryTensor e)).IsCharacter (fun i=>(dim e i:ℂ)) := by
    refine ⟨by simp [dim_unit e hu],?_⟩
    intro i j
    rw [read_ordinaryTensor sd e hu]
    dsimp only [ordinaryTensor]; exact_mod_cast (dim_character e).map_mul i j
  have f := column false _ ord
  have g := column true _ (signedValue_character sd e hu γ)
  have sumD : (∑ i,(dim e i:ℂ)^2)=(fusionGlobalFPDim (C:=C) ℂ:ℂ) := by exact_mod_cast dim_sum e
  have sumE : (∑ i,(x i:ℂ)^2)=γ (signedSquaredDimension sd) := by
    simp only [x,signedValue_eq,←map_pow,←map_sum]
    exact congrArg γ (e.sum_comp (fun j=>positiveLiftDimension sd j^2))
  change (∑ i,(w i:ℂ)*(dim e i:ℂ))=_ at f
  change (∑ i,(s i:ℂ)*(x i:ℂ))=(∑ i,(x i:ℂ)^2)/τ (∑ i,(x i:ℂ)^2) at g
  rw [sumD] at f
  rw [sumE,same,←f] at g
  have val : (∑ i,(s i:ℝ)*x i)=∑ i,(w i:ℝ)*dim e i := by exact_mod_cast g
  have bound i := signedValue_bound sd e hu γ i
  have mid i : (s i:ℝ)*x i ≤ (w i:ℝ)*|x i| := by
    simp only [w,s,Nat.cast_add,Int.cast_sub,Int.cast_natCast]
    nlinarith only [mul_le_mul_of_nonneg_left (le_abs_self (x i)) (Nat.cast_nonneg (α:=ℝ) (m false i)),
      mul_le_mul_of_nonneg_left (neg_le_abs (x i)) (Nat.cast_nonneg (α:=ℝ) (m true i))]
  have upper i : (w i:ℝ)*|x i|≤(w i:ℝ)*dim e i := mul_le_mul_of_nonneg_left (bound i) (Nat.cast_nonneg _)
  refine ⟨w,by simp [w,u,nu],f,fun i hi => ?_⟩
  have endpt := (Finset.sum_eq_sum_iff_of_le (s:=Finset.univ) (fun i _ => (mid i).trans (upper i))).mp val i (Finset.mem_univ _)
  exact mul_left_cancel₀ (by exact_mod_cast hi.ne') (le_antisymm (upper i) (endpt ▸ mid i))

/-- With a repeated ratio, a nonidentity stabilizer produces a nontrivial
proper closed set of labels. Every nonzero entry of its Perron column
belongs to this set. -/
theorem column_support (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C) (hu : e 0=fusionUnitClass ℂ)
    (γ τ : ℂ ≃ₐ[ℚ] ℂ) (moves : τ (fusionGlobalFPDim (C:=C) ℂ:ℂ)≠(fusionGlobalFPDim (C:=C) ℂ:ℂ))
    (strict : γ (signedSquaredDimension sd)≠(fusionGlobalFPDim (C:=C) ℂ:ℂ))
    (same : γ (signedSquaredDimension sd)/τ (γ (signedSquaredDimension sd))=
      (fusionGlobalFPDim (C:=C) ℂ:ℂ) / τ (fusionGlobalFPDim (C:=C) ℂ:ℂ)) :
    ∃ (w : Fin 4 → ℕ) (S : Finset (Fin 4)), w 0=1 ∧
      (∑ i,(w i:ℂ)*(dim e i:ℂ))=(fusionGlobalFPDim (C:=C) ℂ:ℂ)/τ (fusionGlobalFPDim (C:=C) ℂ:ℂ) ∧
      (∀ i, 0<w i → i∈S) ∧ 0∈S ∧ (∃ j∈S,j≠0) ∧ S≠Finset.univ ∧
      ∀ i∈S,∀ j∈S,∀ k,0<categoryTable ℂ e i j k → k∈S := by
  let x := signedValue sd e γ
  let S := Finset.univ.filter (fun i => |x i|=dim e i)
  have mem (i) : i∈S ↔ |x i|=dim e i := by simp [S]
  obtain ⟨w,u,sum,sat⟩ := saturated_column sd e hu γ τ same
  have char := signedValue_character sd e hu γ
  have onec := char.1
  change (x 0:ℂ)=1 at onec
  have one : x 0=1 := by exact_mod_cast onec
  refine ⟨w,S,u,sum,fun i pos => (mem i).mpr (sat i pos),(mem _).mpr (by simp [one,dim_unit e hu]),?_,?_,?_⟩
  · by_contra! fail
    have zero i (h : i≠0) : w i=0 := by by_contra! pos; exact h (fail i ((mem i).mpr (sat i (Nat.pos_of_ne_zero pos))))
    have total : (∑ i,(w i:ℂ)*(dim e i:ℂ))=1 := by
      rw [Finset.sum_eq_single 0,u,dim_unit e hu]; simp
      · intro i _ hi; simp [zero i hi]
      · simp
    rw [total] at sum
    have nz : (fusionGlobalFPDim (C:=C) ℂ:ℂ)≠0 := by exact_mod_cast (fusionGlobalFPDim_pos (C:=C)).ne'
    exact moves ((div_eq_one_iff_eq ((_root_.map_ne_zero τ).mpr nz)).mp sum.symm).symm
  · intro all
    apply strict
    have ds : (∑ i,(dim e i:ℂ)^2)=(fusionGlobalFPDim (C:=C) ℂ:ℂ) := by exact_mod_cast dim_sum e
    rw [←ds,signedSquaredDimension,←e.sum_comp,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_pow,←signedValue_eq]
    have eq := (mem i).mp (all ▸ Finset.mem_univ i)
    exact_mod_cast ((sq_abs (x i)).symm.trans (congrArg (·^2) eq))
  · intro i hi j hj k h
    apply (mem _).mpr
    apply saturated_summands (categoryTable ℂ e) (signedTensor sd e) (dim e) x
      (fun i j k => (signedCoefficient_bounds sd (e i) (e j) (e k)).1) (signedValue_bound sd e hu γ)
      (dim_character e).map_mul _ ((mem _).mp hi) ((mem _).mp hj) h
    intro i j
    have hm := char.2 i j
    rw [read_signedTensor sd e hu] at hm
    change (x i:ℂ)*(x j:ℂ)=∑ k,(signedTensor sd e i j k:ℂ)*(x k:ℂ) at hm
    exact_mod_cast hm

/-- A Fibonacci subring cannot support a nontrivial reciprocal Perron
column with independent basis dimensions. Its complement would contain
another simple satisfying a rank-two fusion rule. -/
theorem no_fibonacci_column (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0=fusionUnitClass ℂ) (ind : LinearIndependent ℚ (fun i => (dim e i:ℂ)))
    (τ : ℂ ≃ₐ[ℚ] ℂ) (moves : τ (fusionGlobalFPDim (C:=C) ℂ:ℂ)≠(fusionGlobalFPDim (C:=C) ℂ:ℂ))
    (inv : τ ((fusionGlobalFPDim (C:=C) ℂ:ℂ)/τ (fusionGlobalFPDim (C:=C) ℂ:ℂ))=
      ((fusionGlobalFPDim (C:=C) ℂ:ℂ)/τ (fusionGlobalFPDim (C:=C) ℂ:ℂ))⁻¹)
    (π : Equiv.Perm (Fin 4)) (p0 : π 0=0) (w : Fin 4 → ℕ) (unit : w 0=1)
    (support : ∀ i,0<w i→i=0 ∨ i=π 1)
    (col : (∑ i,(w i:ℂ)*(dim e i:ℂ))=(fusionGlobalFPDim (C:=C) ℂ:ℂ)/τ (fusionGlobalFPDim (C:=C) ℂ:ℂ))
    (fsq : ∀ k,categoryTable ℂ e (π 1) (π 1) (π k)=(![1,1,0,0] : Fin 4 → ℕ) k)
    (prod : ∀ k,categoryTable ℂ e (π 1) (π 2) (π k)=(![0,0,0,1] : Fin 4 → ℕ) k)
    (a b : ℕ) (xsq : ∀ k,categoryTable ℂ e (π 2) (π 2) (π k)=(![1,0,a,b] : Fin 4 → ℕ) k) : False := by
  let E := π.trans e
  let d := dim E
  let D : ℂ := fusionGlobalFPDim (C:=C) ℂ
  have u : E 0=fusionUnitClass ℂ := by simpa [E,p0] using hu
  have d0 : d 0=1 := dim_unit E u
  have ch := dim_character E
  have fp := ch.positive 1
  have xp := ch.positive 2
  change 0<d 1 at fp
  change 0<d 2 at xp
  have row (i j) : d i*d j=∑ k,(categoryTable ℂ e (π i) (π j) (π k):ℝ)*d k := ch.map_mul i j
  have fib : d 1^2=1+d 1 := by
    simpa [sq,fsq,Fin.sum_univ_four,d0] using row 1 1
  have pair : d 1*d 2=d 3 := by
    simpa [prod,Fin.sum_univ_four] using row 1 2
  have square : d 2^2=1+((a:ℝ)+b*d 1)*d 2 := by
    have eq := row 2 2
    simp [xsq,Fin.sum_univ_four,d0,←pair] at eq
    linear_combination eq
  have value : D=(1+(d 1:ℂ)^2)*(1+(d 2:ℂ)^2) := by
    have eq := (dim_sum E).symm
    change fusionGlobalFPDim (C:=C) ℂ=∑ i,d i^2 at eq
    simp only [Fin.sum_univ_four,d0,←pair] at eq
    change (fusionGlobalFPDim (C:=C) ℂ:ℂ)=_
    exact_mod_cast (show fusionGlobalFPDim (C:=C) ℂ=(1+d 1^2)*(1+d 2^2) by rw [eq]; ring)
  have zero (i : Fin 4) (i0 : i≠0) (i1 : i≠1) : w (π i)=0 := by
    by_contra! pos
    rcases support _ (Nat.pos_of_ne_zero pos) with eq|eq
    · exact i0 (π.injective (eq.trans p0.symm))
    · exact i1 (π.injective eq)
  let n := w (π 1)
  have perron : D/τ D=1+(n:ℂ)*(d 1:ℂ) := by
    rw [←Equiv.sum_comp π (fun i=>(w i:ℂ)*(dim e i:ℂ))] at col
    change (∑ i,(w (π i):ℂ)*(d i:ℂ))=D/τ D at col
    simpa only [Fin.sum_univ_four,p0,unit,d0,zero 2 (by decide) (by decide),
      zero 3 (by decide) (by decide),Nat.cast_one,Nat.cast_zero,Complex.ofReal_one,
      one_mul,zero_mul,add_zero,n] using col.symm
  have nz : D≠0 := by dsimp only [D]; exact_mod_cast (fusionGlobalFPDim_pos (C:=C)).ne'
  have npos : n≠0 := by
    intro eq
    simp only [eq,Nat.cast_zero,zero_mul,add_zero] at perron
    exact moves ((div_eq_one_iff_eq ((_root_.map_ne_zero τ).mpr nz)).mp perron).symm
  have n1 := fibonacci_quotient_coefficient sd τ fp fib n npos perron
  simp only [n1,Nat.cast_one,one_mul] at perron
  have b0 := fibonacci_column_square fp xp fib a b square D value τ perron inv
  subst b
  simp only [Nat.cast_zero,zero_mul,add_zero] at square
  have bound := RankTwo.closed_square_multiplicity_le_one E u (j:=(2:Fin 4)) (by decide) (by
    change categoryTable ℂ e (π 2) (π 2) (π 0)=1
    rw [xsq]; rfl) (by
    intro k k0 k2
    change categoryTable ℂ e (π 2) (π 2) (π k)=0
    rw [xsq]
    fin_cases k <;> simp_all)
  change categoryTable ℂ e (π 2) (π 2) (π 2)≤1 at bound
  rw [xsq] at bound
  change a≤1 at bound
  have inj : Function.Injective d := by
    intro i j eq
    exact π.injective (ind.injective (show (dim e (π i):ℂ)=(dim e (π j):ℂ) by exact_mod_cast eq))
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp bound with az|ao
  · have eq : d 2=1 := by rw [az] at square; norm_num at square; exact square.resolve_right (by linarith)
    exact (by decide : (2:Fin 4)≠0) (inj (eq.trans d0.symm))
  · have eq : d 2=d 1 := by
      rw [ao] at square
      norm_num at square
      have ge : 1<d 1 := by
        by_contra! h
        nlinarith only [fib,fp,mul_nonpos_of_nonneg_of_nonpos fp.le (sub_nonpos.mpr h)]
      have same : (d 2-d 1)*(d 2+d 1-1)=0 := by linear_combination square-fib
      exact sub_eq_zero.mp ((mul_eq_zero.mp same).resolve_right (by linarith))
    exact (by decide : (2:Fin 4)≠1) (inj eq)

/-- In the quartic orbit of §3.5 all four conjugates of the normalized
ratio are distinct. -/
theorem ratio_injective (sd : SelfDualSimples C) (e : Fin 4 ≃ SimpleClass C)
    (hu : e 0=fusionUnitClass ℂ) {v w : ℝ}
    (A : QuarticReciprocalOrbit (fusionGlobalFPDim (C:=C) ℂ) (signedSquaredDimension sd)
      (signedDimensionField sd) v w) : Function.Injective A.α := by
  by_contra repeated
  obtain ⟨τ,moves,_,inv,same⟩ := A.stabilizing_conjugate sd repeated
  have strict : A.γ (signedSquaredDimension sd)≠(fusionGlobalFPDim (C:=C) ℂ:ℂ) := by
    intro eq
    have eq' := (A.perron 0).symm.trans ((congrArg (A.τ 0) eq).symm.trans (A.signed 0))
    exact A.strict.ne (Complex.ofReal_injective (inv_injective eq'))
  obtain ⟨w',S,unit,col,support,unitMem,nonunit,proper,closed⟩ := column_support sd e hu A.γ τ moves strict same
  have ind := dim_independent sd e A.τ A.dist
  obtain ⟨π,p0,Sval,fsq,prod,a,b,xsq⟩ := fibonacci_subring_of_closed sd e hu ind S unitMem nonunit proper closed
  apply no_fibonacci_column sd e hu ind τ moves inv π p0 w' unit _ col fsq prod a b xsq
  intro i hi
  simpa [Sval] using support i hi

end CatLib.RankFour.QuarticPrimitive
