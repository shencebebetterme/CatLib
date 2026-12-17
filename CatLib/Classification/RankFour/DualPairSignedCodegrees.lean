/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 20:15:52 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.DualPairDimensionField
public import CatLib.Classification.RankFour.DualPairCodegreeProjector
public import CatLib.Classification.RankFour.DualPairMass
public import CatLib.Classification.RankFour.DualPairGauge

/-! # The signed codegree and its repeated nonreal partner -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CatLib CatLib.FusionCenter IntermediateField
open scoped Classical
namespace CatLib.RankFour.DualPairCover
set_option backward.isDefEq.respectTransparency false
variable (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

/-- Intrinsic global dimension as a sum of squares of the normalized simple dimensions. -/
theorem dimension_sum_square :
    categoricalDimOfIso ℂ (fun i : SimpleClass C => comparison.app i.rep) = ∑ i, dimension C i^2 := by
  have base : categoricalDimOfIso ℂ (fun i : SimpleClass C => comparison.app i.rep) =
      ∑ i : SimpleClass C, squaredNormOfIso ℂ (comparison.app i.rep) := by
    unfold categoricalDimOfIso
    congr 1
    ext i
    simp
  rw [base]
  exact Finset.sum_congr rfl fun i _ => squaredNorm_of_balanced ℂ (balanced_simple i.rep)

/-- The nonreal row of the actual signed presentation gives divisibility by
its repeated integral codegree, as required by equation (4.4). -/
theorem dimension_div_pairCodegree (x : Fin 4 ≃ SimpleClass C) (u : x 0 = fusionUnitClass ℂ)
    (dual : ∀ i, fusionDualClass ℂ (x i) = x (pairDual i)) (a b c d e f : ℤ)
    (tab : (fun i j l => signedCoefficient C (x i) (x j) (x l)) = dualPairTable a b c d e f)
    (asoc : DualPairEquations a b c d e f) :
    IsIntegral ℤ ((∑ i, dimension C i^2)/(pairCodegree c d e f : ℂ)) := by
  obtain ⟨z,_,row,code⟩ := nonreal_character_pair asoc
  let d0 : Fin 4 → ℂ := ![1,c-d,z,star z]
  let χ (i : SimpleClass C) := d0 (x.symm i)
  have val (i) : χ (x i) = d0 i := by simp [χ]
  have unit : χ (fusionUnitClass ℂ) = 1 := by rw [←u,val]; rfl
  have mult (i j) : χ i*χ j = ∑ l, (signedCoefficient C i j l : ℂ)*χ l := by
    obtain ⟨i,rfl⟩ := x.surjective i
    obtain ⟨j,rfl⟩ := x.surjective j
    rw [← x.sum_comp]
    simp only [val]
    have coeff (k) : signedCoefficient C (x i) (x j) (x k) = dualPairTable a b c d e f i j k :=
      congrFun (congrFun (congrFun tab i) j) k
    simp only [coeff,dualPairTable_intCast]
    exact row i j
  have stars (i) : d0 (pairDual i) = star (d0 i) := by
    fin_cases i <;> simp [d0,pairDual,Matrix.cons_val]
  have g : ∑ i, χ i*χ (fusionDualClass ℂ i) = (pairCodegree c d e f : ℂ) := by
    rw [← x.sum_comp]
    simpa only [dual,val,stars] using code
  have pos : 0 < pairCodegree c d e f := by unfold pairCodegree; positivity
  have nonzero : (∑ i, χ i*χ (fusionDualClass ℂ i)) ≠ 0 := g ▸ (by exact_mod_cast pos.ne')
  have out := signed_quotient C (fun i => comparison.app i.rep) χ unit mult nonzero
  rwa [g,dimension_sum_square C] at out


open scoped CatLib.RankFour.DualPairCover.Cover

/-- The global intrinsic dimension is divisible by every conjugate of the
Perron codegree. This includes the mixed quotient used when the larger
signed codegree belongs to the other real embedding. -/
theorem dimension_div_conjugate_fp (σ : ℂ ≃+* ℂ) :
    IsIntegral ℤ ((∑ i, dimension C i^2)/σ (fusionGlobalFPDim (C := C) ℂ : ℂ)) := by
  let : Finite (SimpleClass (Cover C)) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (Cover C))
  let D := (fusionGlobalFPDim (C := C) ℂ : ℂ)
  obtain ⟨χ,pos⟩ := exists_positive_grothendieck_character (C := Cover C)
  let h := σ.toRingHom.comp (Complex.ofRealHom.comp χ)
  have dual (i : SimpleClass (Cover C)) : h (GrothendieckRing.of (i.repᘁ : Cover C)) = h (GrothendieckRing.of i.rep) :=
    congrArg (fun r : ℝ => σ (r:ℂ)) (ModularDimension.character_rightDual χ pos i.rep)
  have val : CharacterProjector.codegree h = 2*σ D := by
    have eq := congrArg (fun r : ℝ => σ (r:ℂ)) (ModularDimension.globalFPDim_of_character χ pos)
    rw [globalFPDim_twice C] at eq
    simpa [CharacterProjector.codegree,h,D,map_ofNat] using eq.symm
  have nz : D ≠ 0 := by
    have hp : 0 < fusionGlobalFPDim (C := Cover C) ℂ := by
      rw [ModularDimension.globalFPDim_of_character χ pos]
      exact Finset.sum_pos (fun i _ => sq_pos_of_pos (pos i)) (Finset.univ_nonempty_iff.mpr ⟨fusionUnitClass ℂ⟩)
    rw [globalFPDim_twice C] at hp
    change ((fusionGlobalFPDim (C := C) ℂ:ℝ):ℂ) ≠ 0
    exact_mod_cast (show fusionGlobalFPDim (C := C) ℂ ≠ 0 by intro z; simp [z] at hp)
  have hn : CharacterProjector.codegree h ≠ 0 := val ▸ mul_ne_zero (by norm_num) ((_root_.map_ne_zero σ).mpr nz)
  obtain ⟨Y,eq⟩ := CharacterProjector.quotient_is_dimension (coverPivotal C) h dual (coverPivotal_spherical C) hn
  have integral : IsIntegral ℤ _ := eq ▸ pivotalDimension_isIntegral ℂ (coverPivotal C) Y
  rw [globalPivotalDimension_twice C (coverPivotal C) (coverPivotal_dimension C) (fun i => comparison.app i.rep),
    dimension_sum_square C,val] at integral
  simpa only [mul_div_mul_left _ _ (by norm_num : (2:ℂ) ≠ 0)] using integral

/-- Simple values of the signed row are algebraic integers in every embedding. -/
theorem dimension_integral (i : SimpleClass C) : IsIntegral ℤ (dimension C i) := by
  let X : Cover C := ⟨i.rep, lift C i.rep⟩
  have val : pivotalDimension ℂ (coverPivotal C) X = dimension C i := coverPivotal_dimension C X
  rw [← val]
  exact pivotalDimension_isIntegral ℂ (coverPivotal C) X

end CatLib.RankFour.DualPairCover
