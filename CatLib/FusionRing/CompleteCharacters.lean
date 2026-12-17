/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:56:51 +08:00
-/
module

public import CatLib.FusionRing.Analysis.Spectrum
public import CatLib.FusionRing.ComplexBasedRing
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.Jacobson.Semiprimary

/-! # Complete characters of a commutative based ring in characteristic zero

Split the semisimple complexification into residue fields. All the
character values are algebraic, so the column identity can be transported
to any algebraically closed field of characteristic zero.
-/

@[expose] public section
noncomputable section
namespace CatLib.BasedRingData
open scoped TensorProduct Classical

variable {I A : Type*} [Fintype I] [CommRing A] (B : BasedRingData I A)

include B in
/-- A commutative based ring has as many complex characters as basis elements. -/
theorem exists_complex_characters : ∃ χ : I → A →+* ℂ, Function.Injective χ := by
  let V := ℂ ⊗[ℤ] A
  let b := B.basis.baseChange ℂ
  let : FiniteDimensional ℂ V := Module.Finite.of_basis b
  let : IsSemisimpleRing V := B.complexification_isSemisimpleRing
  let : IsArtinianRing V := isArtinian_of_tower ℂ inferInstance
  let := Fintype.ofFinite (MaximalSpectrum V)
  let e (m : MaximalSpectrum V) : (V ⧸ m.asIdeal) ≃ₐ[ℂ] ℂ :=
    (AlgEquiv.ofBijective (Algebra.ofId ℂ _) IsAlgClosed.algebraMap_bijective_of_isIntegral).symm
  let E := ((IsArtinianRing.equivPi V).restrictScalars ℂ).trans (AlgEquiv.piCongrRight e)
  have card : Fintype.card I = Fintype.card (MaximalSpectrum V) := by
    rw [← Module.finrank_eq_card_basis b, E.toLinearEquiv.finrank_eq, Module.finrank_pi]
  let v := Fintype.equivOfCardEq card
  let F (i : I) : V →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ _ (v i)).comp E.toAlgHom
  let L := AlgHom.liftEquiv ℤ ℂ A ℂ
  refine ⟨fun i => (L.symm (F i)).toRingHom, fun i j h => ?_⟩
  have f : F i = F j := L.symm.injective (AlgHom.ext fun x => DFunLike.congr_fun h x)
  by_contra ne
  have eq := DFunLike.congr_fun f (E.symm (Pi.single (v i) 1))
  change E (E.symm _) (v i) = E (E.symm _) (v j) at eq
  simp [v.injective.ne (Ne.symm ne)] at eq

/-- The formal codegree, using dual basis elements even for nonreal characters. -/
def characterCodegree {k : Type*} [Field k] (χ : A →+* k) : k :=
  ∑ i, χ (B.basis i) * χ (B.basis (B.dual i))

theorem characterCodegree_eq_mass (hu : B.IsUnital) (χ : A →+* ℂ) :
    B.characterCodegree χ = (B.rowMass χ : ℂ) := by
  simp only [characterCodegree, B.character_star hu, rowMass, Complex.ofReal_sum,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, Complex.star_def]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

/-- Simultaneous nonvanishing of formal codegrees and the diagonal
column identity over an arbitrary algebraically closed field. -/
theorem exists_orthogonal_characters (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    (hu : B.IsUnital) :
    ∃ χ : I → A →+* k, (∀ j, B.characterCodegree (χ j) ≠ 0) ∧
      ∀ i, ∑ j, χ j (B.basis i) * χ j (B.basis (B.dual i)) / B.characterCodegree (χ j) = 1 := by
  obtain ⟨ρ, inj⟩ := B.exists_complex_characters
  let K := algebraicClosure ℚ ℂ
  let := Module.Finite.of_basis B.basis
  let ξ (j : I) := (ρ j).codRestrict K (fun x => mem_algebraicClosure_iff'.mpr
    (((IsIntegral.of_finite ℤ x).map (ρ j).toIntAlgHom).tower_top (A := ℚ)))
  let σ : K →ₐ[ℚ] k := IsAlgClosed.lift
  have nz (j) : B.characterCodegree (ξ j) ≠ 0 := by
    intro h
    have eq := congrArg K.val h
    simp only [characterCodegree, map_sum, map_mul, map_zero] at eq
    change B.characterCodegree (ρ j) = 0 at eq
    rw [B.characterCodegree_eq_mass hu] at eq
    exact (Complex.ofReal_ne_zero.mpr (B.rowMass_pos hu (ρ j)).ne') eq
  refine ⟨fun j => σ.toRingHom.comp (ξ j), fun j => ?_, fun i => ?_⟩
  · simpa only [characterCodegree, map_sum, map_mul, RingHom.comp_apply] using (map_ne_zero σ.toRingHom).mpr (nz j)
  · have h : ∑ j, ξ j (B.basis i) * ξ j (B.basis (B.dual i)) / B.characterCodegree (ξ j) = 1 := by
      apply K.val.injective
      simp only [characterCodegree, map_sum, map_mul, map_div₀, map_one]
      change ∑ j, ρ j (B.basis i) * ρ j (B.basis (B.dual i)) / B.characterCodegree (ρ j) = 1
      obtain ⟨e, he⟩ := hu
      have col := B.character_column_orthogonality ρ inj (fun j => B.character_star ⟨e,he⟩ (ρ j)) e he i i
      rw [ite_eq_left rfl] at col
      refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) col
      rw [B.characterCodegree_eq_mass ⟨e,he⟩, B.character_star ⟨e,he⟩, mul_comm]
      rfl
    simpa only [characterCodegree, map_sum, map_mul, map_div₀, map_one, RingHom.comp_apply] using congrArg σ.toRingHom h

end CatLib.BasedRingData
