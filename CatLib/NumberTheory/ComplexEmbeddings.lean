/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 22:11:41 +08:00
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.IsAlgClosed.Classification
public import Mathlib.Algebra.Algebra.Hom.Rat

/-! # Extending embeddings of algebraic subfields to the complex numbers -/

@[expose] public section
noncomputable section
namespace CatLib

/-- Every automorphism of the field of algebraic numbers extends to the
complex numbers. Fix a transcendence basis and extend over its algebraic closure. -/
theorem extend_algebraicNumbers_aut (σ : algebraicClosure ℚ ℂ ≃+* algebraicClosure ℚ ℂ) :
    ∃ τ : ℂ ≃+* ℂ, ∀ z : algebraicClosure ℚ ℂ, τ z = ↑(σ z) := by
  classical
  let A := algebraicClosure ℚ ℂ
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis A ℂ
  let v : s → ℂ := Subtype.val
  let R := Algebra.adjoin A (Set.range v)
  let : IsAlgClosure R ℂ := IsAlgClosed.isAlgClosure_of_transcendence_basis v hs
  let e : MvPolynomial s A ≃ₐ[A] R := hs.1.aevalEquiv
  let f := e.symm.toRingEquiv.trans ((MvPolynomial.mapEquiv s σ).trans e.toRingEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ f, fun z => ?_⟩
  have comm : f (algebraMap A R z) = algebraMap A R (σ z) := by
    change e (MvPolynomial.map σ (e.symm (algebraMap A R z))) = _
    rw [e.symm.commutes]
    change e (MvPolynomial.map σ (MvPolynomial.C z)) = _
    rw [MvPolynomial.map_C]
    exact e.commutes _
  exact (IsAlgClosure.equivOfEquiv_algebraMap ℂ ℂ f (algebraMap A R z)).trans
    (congrArg (algebraMap R ℂ) comm)

/-- An irrational algebraic number is moved by some automorphism of ℂ. -/
theorem exists_complex_aut_moving {z : ℂ} (ha : z ∈ algebraicClosure ℚ ℂ)
    (hn : ¬ ∃ q : ℚ, (q : ℂ) = z) : ∃ σ : ℂ ≃+* ℂ, σ z ≠ z := by
  let A := algebraicClosure ℚ ℂ
  let t : A := ⟨z, ha⟩
  have ht : t ∉ Set.range (algebraMap ℚ A) := by
    rintro ⟨q, eq⟩
    exact hn ⟨q, congrArg Subtype.val eq⟩
  rw [InfiniteGalois.mem_range_algebraMap_iff_fixed] at ht
  push Not at ht
  obtain ⟨f, hf⟩ := ht
  obtain ⟨σ, hσ⟩ := extend_algebraicNumbers_aut f.toRingEquiv
  refine ⟨σ, fun e => hf (Subtype.val_injective ?_)⟩
  exact (hσ t).symm.trans e

set_option backward.isDefEq.respectTransparency false in
/-- An embedding of any algebraic intermediate field of ℂ extends to an
automorphism of ℂ fixing the rationals. -/
theorem extend_complex_embedding (K : IntermediateField ℚ ℂ) [Algebra.IsAlgebraic ℚ K]
    (φ : K →ₐ[ℚ] ℂ) : ∃ σ : ℂ ≃ₐ[ℚ] ℂ, ∀ x : K, σ (x : ℂ) = φ x := by
  let A := algebraicClosure ℚ ℂ
  have sub : K ≤ A := fun z hz =>
    mem_algebraicClosure_iff'.mpr ((Algebra.IsIntegral.isIntegral (R := ℚ) (⟨z,hz⟩ : K)).map K.val)
  let e := IntermediateField.restrictAlgEquiv sub
  let f : IntermediateField.restrict sub →ₐ[ℚ] A := (φ.codRestrict A.toSubalgebra fun x => mem_algebraicClosure_iff'.mpr
    ((Algebra.IsIntegral.isIntegral (R := ℚ) x).map φ)).comp e.symm.toAlgHom
  let : IsAlgClosed A := IsAlgClosure.isAlgClosed ℚ
  let g := f.liftNormal A
  let γ := AlgEquiv.ofBijective g (g.normal_bijective ℚ A A)
  obtain ⟨σ,hσ⟩ := extend_algebraicNumbers_aut γ.toRingEquiv
  refine ⟨σ.toRatAlgEquiv,fun x => ?_⟩
  let y := e x
  have eq := (hσ y.val).trans (congrArg Subtype.val (AlgHom.liftNormal_commutes f A y))
  change σ (x : ℂ) = φ (e.symm (e x)) at eq
  simpa using eq

end CatLib

namespace CatLib.RankThree
export CatLib (extend_algebraicNumbers_aut exists_complex_aut_moving)
end CatLib.RankThree
