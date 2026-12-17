/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
public import CatLib.FusionCategory.Center.CharacterProjector
public import CatLib.Classification.RankThree.SphericalCover.SignedField

/-! # The unsigned conjugate codegrees belong to the signed dimension field -/

@[expose] public section
noncomputable section
namespace CatLib.RankThree

open CategoryTheory CatLib IntermediateField
open CatLib.RankTwo SelfDualSphericalization CatLib.CharacterProjector
open scoped IntermediateField
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  (sd : SelfDualSimples C) (e : Fin 3 ≃ SimpleClass C)

open scoped CatLib.SelfDualSphericalization.Cover

/-- Applying a field automorphism to the positive character of the cover
gives a dual-invariant character with the conjugate codegree. Its transfer
projector detects this codegree inside the signed dimension field. -/
theorem conjugateFPDim_mem_liftDimensionField (τ : ℂ ≃+* ℂ) :
    τ (fusionGlobalFPDim (C := C) ℂ : ℂ) ∈ adjoin ℚ (Set.range (liftDimension sd e)) := by
  classical
  let L := adjoin ℚ (Set.range (liftDimension sd e))
  let : Finite (SimpleClass (Cover sd)) := FiniteAbelianCategory.finite_simples (k := ℂ)
  let := Fintype.ofFinite (SimpleClass (Cover sd))
  let d := (fusionGlobalFPDim (C := C) ℂ : ℂ)
  obtain ⟨χ, hχ⟩ := exists_positive_grothendieck_character (C := Cover sd)
  let ω := τ.toRingHom.comp (Complex.ofRealHom.comp χ)
  have dual (i : SimpleClass (Cover sd)) : ω (GrothendieckRing.of (i.repᘁ : Cover sd)) = ω (GrothendieckRing.of i.rep) :=
    congrArg ω (GrothendieckRing.of_iso (cover_selfDual sd i.rep).some.symm)
  have val : codegree ω = 2 * τ d := by
    have eq := congrArg (fun r : ℝ => τ (r : ℂ)) (ModularDimension.globalFPDim_of_character χ hχ)
    rw [globalFPDim_twice sd] at eq
    have htwo : τ (2 : ℂ) = 2 := map_ofNat τ 2
    simpa [codegree, ω, d, htwo] using eq.symm
  have nn : d ≠ 0 := by
    have pos : 0 < fusionGlobalFPDim (C := Cover sd) ℂ := by
      rw [ModularDimension.globalFPDim_of_character χ hχ]
      exact Finset.sum_pos (fun i _ => sq_pos_of_pos (hχ i)) (Finset.univ_nonempty_iff.mpr ⟨fusionUnitClass ℂ⟩)
    rw [globalFPDim_twice sd] at pos
    dsimp only [d]
    have nz : fusionGlobalFPDim (C := C) ℂ ≠ 0 := fun hz => by simp [hz] at pos
    exact_mod_cast nz
  have hn : codegree ω ≠ 0 := by
    rw [val]
    exact mul_ne_zero (by norm_num) ((_root_.map_ne_zero τ).mpr nn)
  have hd (i : SimpleClass C) : quantumDimension ℂ (lift sd i.rep).1.hom ∈ L.toSubfield := by
    obtain ⟨j,rfl⟩ := e.surjective i
    exact subset_adjoin ℚ _ ⟨j,rfl⟩
  have mem := codegree_mem (coverPivotal sd) ω dual (coverPivotal_spherical sd) hn L.toSubfield
    (signedDimension_mem sd _ hd)
  rw [val] at mem
  have two : (2 : ℂ) ∈ L.toSubfield := by exact_mod_cast natCast_mem L.toSubfield 2
  have div := L.toSubfield.div_mem mem two
  change τ d ∈ L.toSubfield
  convert div using 1
  ring

/-- Every root of the irreducible unsigned codegree cubic lies in the signed
dimension field. The extension from the algebraic numbers to the complex
numbers allows the categorical character projector to be applied upstairs. -/
theorem codegreeRoot_mem_liftDimensionField (P : Parameters) (hc : P.IsCubic)
    (ht : categoryTable ℂ e = selfDualTable P.k P.l P.m P.n) {z : ℂ}
    (hz : Polynomial.aeval z (P.codegreePolynomial.map (Int.castRingHom ℚ)) = 0) :
    z ∈ adjoin ℚ (Set.range (liftDimension sd e)) := by
  let A := algebraicClosure ℚ ℂ
  let f := P.codegreePolynomial.map (Int.castRingHom ℚ)
  let d := (fusionGlobalFPDim (C := C) ℂ : ℂ)
  have fm : f.Monic := by
    dsimp only [f]
    rw [← P.casimir_charpoly]
    exact P.casimirMatrix.charpoly_monic.map _
  have hd : Polynomial.aeval d f = 0 := fp_codegree_root e P ht
  let x : A := ⟨d,mem_algebraicClosure_iff'.mpr ⟨f,fm,hd⟩⟩
  let y : A := ⟨z,mem_algebraicClosure_iff'.mpr ⟨f,fm,hz⟩⟩
  have xroot : Polynomial.aeval x f = 0 := Subtype.ext ((Polynomial.aeval_algHom_apply A.val x f).symm.trans hd)
  have yroot : Polynomial.aeval y f = 0 := Subtype.ext ((Polynomial.aeval_algHom_apply A.val y f).symm.trans hz)
  have minp : f = minpoly ℚ x := minpoly.eq_of_irreducible_of_monic hc xroot fm
  obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root'
    (show IsAlgebraic ℚ x from (show IsIntegral ℚ x from ⟨f,fm,xroot⟩).isAlgebraic) (minp ▸ yroot)
  obtain ⟨τ, hτ⟩ := extend_algebraicNumbers_aut σ.toRingEquiv
  have eq : τ d = z := (hτ x).trans (congrArg Subtype.val hσ)
  exact eq ▸ conjugateFPDim_mem_liftDimensionField sd e τ

/-- The signed dimension field is the splitting field of the unsigned
codegree cubic. Its Galois group is cyclic of order three. -/
theorem liftDimensionField_cyclic (hu : e 0 = fusionUnitClass ℂ)
    (P : Parameters) (hc : P.IsCubic)
    (ht : categoryTable ℂ e = selfDualTable P.k P.l P.m P.n) :
    let L := adjoin ℚ (Set.range (liftDimension sd e))
    let f := P.codegreePolynomial.map (Int.castRingHom ℚ)
    f.IsSplittingField ℚ L ∧ IsGalois ℚ L ∧ Nat.card (L ≃ₐ[ℚ] L) = 3 ∧ IsCyclic (L ≃ₐ[ℚ] L) := by
  let L := adjoin ℚ (Set.range (liftDimension sd e))
  let f := P.codegreePolynomial.map (Int.castRingHom ℚ)
  let d := (fusionGlobalFPDim (C := C) ℂ : ℂ)
  obtain ⟨equal, degree⟩ := liftDimensionField_eq_fp sd e hu P hc ht
  have eq : L = adjoin ℚ (f.rootSet ℂ) := by
    apply le_antisymm
    · rw [show L = ℚ⟮d⟯ from equal,adjoin_simple_le_iff]
      exact subset_adjoin _ _ (Polynomial.mem_rootSet.mpr ⟨hc.ne_zero,fp_codegree_root e P ht⟩)
    · exact adjoin_le_iff.mpr fun _ hz => codegreeRoot_mem_liftDimensionField sd e P hc ht (Polynomial.mem_rootSet.mp hz).2
  let : f.IsSplittingField ℚ L := eq ▸ IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  let : Normal ℚ L := Normal.of_isSplittingField (hFEp := ‹f.IsSplittingField ℚ L›)
  let : FiniteDimensional ℚ L := (liftDimensionField_finite sd e hu).1
  let : IsGalois ℚ L := ⟨⟩
  have card : Nat.card (L ≃ₐ[ℚ] L) = 3 := (IsGalois.card_aut_eq_finrank ℚ L).trans degree
  exact ⟨inferInstance,inferInstance,card,isCyclic_of_prime_card card⟩

end CatLib.RankThree
