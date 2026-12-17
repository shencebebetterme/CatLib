/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.Classification.RankThree.Cubic.CyclotomicSigned
public import Mathlib.Algebra.Algebra.Hom.Rat

/-! # The three cubic lifts on complex scalars

Restrict the cubic field to the algebraic numbers, construct its three
cyclotomic-fixing lifts there, and extend them to the complex numbers.
-/

@[expose] public section
noncomputable section

namespace CatLib.RankThree

open IntermediateField Polynomial
open scoped IntermediateField

/-- On the complex numbers, all three embeddings can still be extended
simultaneously with pointwise fixed indicator fields. -/
theorem three_complex_lifts (L : IntermediateField ℚ ℂ) (degree : Module.finrank ℚ L = 3) :
    ∃ (σ : Fin 3 ≃ (L →ₐ[ℚ] ℂ)) (τ : Fin 3 → (ℂ ≃ₐ[ℚ] ℂ)),
      (∀ i (x : L), τ i x = σ i x) ∧ ∀ i r, 1 ≤ r → r ≤ 6 →
        ∀ x : indicatorField ℂ r, τ i x = x := by
  classical
  let A := algebraicClosure ℚ ℂ
  have : FiniteDimensional ℚ L := FiniteDimensional.of_finrank_pos (by omega)
  have sub : L ≤ A := by
    intro x hx
    exact mem_algebraicClosure_iff'.mpr ((Algebra.IsIntegral.isIntegral (R := ℚ) (⟨x,hx⟩ : L)).map L.val)
  let B := IntermediateField.restrict sub
  let e := restrictAlgEquiv sub
  have dim : Module.finrank ℚ B = 3 := e.toLinearEquiv.finrank_eq.symm.trans degree
  let : IsAlgClosed A := IsAlgClosure.isAlgClosed ℚ
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot A 120
  obtain ⟨σ,τ,hτ,fix⟩ := three_cubic_lifts B dim hζ
  choose f hf using fun i => extend_algebraicNumbers_aut (τ i).toRingEquiv
  let ρ (i : Fin 3) := (f i).toRatAlgEquiv.toAlgHom.comp L.val
  have inj : Function.Injective ρ := by
    intro i j he
    apply σ.injective (AlgHom.ext fun x => Subtype.ext ?_)
    let y : L := ⟨x.val.val,(mem_restrict sub x.val).mp x.property⟩
    have eq : f i y = f j y := DFunLike.congr_fun he y
    rw [← hτ i x, ← hτ j x]
    exact (hf i x.val).symm.trans (eq.trans (hf j x.val))
  have card : Fintype.card (Fin 3) = Fintype.card (L →ₐ[ℚ] ℂ) := by
    rw [Fintype.card_fin, Fintype.card_eq_nat_card, ← Field.finSepDegree_eq_of_isAlgClosed,
      Field.finSepDegree_eq_finrank_of_isSeparable, degree]
  let embeddings := Equiv.ofBijective ρ ((Fintype.bijective_iff_injective_and_card ρ).mpr ⟨inj, card⟩)
  refine ⟨embeddings,fun i => (f i).toRatAlgEquiv,fun _ _ => rfl,fun i r hr hr' x => ?_⟩
  let K := indicatorField ℂ r
  have fixedRoots (z : ℂ) (hz : z^(2*r) = 1) : f i z = z := by
    have int : IsIntegral ℚ z := ⟨X^(2*r) - C (1 : ℚ), monic_X_pow_sub_C 1 (by omega),by simp [hz]⟩
    let z₀ : A := ⟨z,mem_algebraicClosure_iff'.mpr int⟩
    have hz₀ : z₀ ^ (2*r) = 1 := Subtype.ext hz
    have mem : z₀ ∈ indicatorField A r := IntermediateField.subset_adjoin ℚ _ hz₀
    exact (hf i z₀).trans (congrArg Subtype.val (fix i r hr hr' ⟨_,mem⟩))
  have eq : (f i).toRatAlgEquiv.toAlgHom.comp K.val = K.val := by
    apply adjoin_algHom_ext ℚ
    exact fun z hz => fixedRoots z hz
  exact DFunLike.congr_fun eq x

end CatLib.RankThree
