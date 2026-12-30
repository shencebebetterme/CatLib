/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 18:22:44 +08:00
-/
module

public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.RingTheory.Algebraic.Cardinality

/-! # Changing the coefficient place over a countable field

Adapted from constantterm/gln at 9924a353b78b2920c20fdf585ae0e302d6206451
(Apache 2.0, see LICENSES/gln). We use the cardinality argument from
Reciprocity/RegularWeight/FieldTheory/AuxiliaryFields/PadicComplexIsomorphism.lean
and specialize the extension argument in ForMathlib/Field/Automorphism/Steinitz.lean
to a field as common base. This lets us prescribe the embedding of the
trace field before extending to the full field of coefficients.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Cardinal

variable (p : ℕ) [Fact p.Prime]

private theorem padic_le : #ℚ_[p] ≤ 𝔠 := by
  have h₁ : #ℚ_[p] ≤ #(CauSeq ℚ (padicNorm p)) :=
    Cardinal.mk_le_of_surjective (f := fun s => (CauSeq.Completion.mk s : ℚ_[p])) (fun x =>
      Quotient.inductionOn (x : CauSeq.Completion.Cauchy (padicNorm p)) fun s => ⟨s, rfl⟩)
  have h₂ : #(CauSeq ℚ (padicNorm p)) ≤ #(ℕ → ℚ) := Cardinal.mk_subtype_le _
  have h₃ : #(ℕ → ℚ) = 𝔠 := by
    rw [← Cardinal.power_def, Cardinal.mkRat, Cardinal.mk_nat, Cardinal.aleph0_power_aleph0]
  exact h₁.trans (h₂.trans h₃.le)

private theorem padic_card : #(PadicAlgCl p) = 𝔠 := by
  apply le_antisymm
  · exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] (PadicAlgCl p)).trans
      (max_le (padic_le p) aleph0_le_continuum)
  · exact (continuum_le_cardinal_of_nontriviallyNormedField ℚ_[p]).trans
      (Cardinal.mk_le_of_injective (algebraMap ℚ_[p] (PadicAlgCl p)).injective)

variable {p}

theorem padic_extend {K : Type} [Field K] [Countable K]
    (i : K →+* ℂ) (j : K →+* PadicAlgCl p) :
    ∃ ι : ℂ ≃+* PadicAlgCl p, ∀ x, ι (i x) = j x := by
  let := i.toAlgebra
  let := j.toAlgebra
  obtain ⟨B,hB⟩ := exists_isTranscendenceBasis K ℂ
  obtain ⟨D,hD⟩ := exists_isTranscendenceBasis K (PadicAlgCl p)
  have eq {L : Type} [Field L] [IsAlgClosed L] [Algebra K L] {S : Set L}
      (h : IsTranscendenceBasis K ((↑) : S → L)) (e : #L = 𝔠) : #S = 𝔠 := by
    exact (IsAlgClosed.cardinal_eq_cardinal_transcendence_basis_of_aleph0_lt'
      _ h mk_le_aleph0 (aleph0_lt_continuum.trans_eq e.symm)).symm.trans e
  obtain ⟨b⟩ : Nonempty (B ≃ D) := Cardinal.eq.mp ((eq hB mk_complex).trans
    (eq hD (padic_card p)).symm)
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hB
  let := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hD
  let e := hB.1.aevalEquiv.symm.trans ((MvPolynomial.renameEquiv K b).trans hD.1.aevalEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv ℂ (PadicAlgCl p) e.toRingEquiv, fun x => ?_⟩
  have h := IsAlgClosure.equivOfEquiv_algebraMap ℂ (PadicAlgCl p) e.toRingEquiv
    (algebraMap K _ x)
  rw [AlgEquiv.coe_toRingEquiv, e.commutes] at h
  exact h

theorem padic_iso (p : ℕ) [Fact p.Prime] : Nonempty (ℂ ≃+* PadicAlgCl p) := by
  obtain ⟨e,_⟩ := padic_extend (Rat.castHom ℂ) (Rat.castHom (PadicAlgCl p))
  exact ⟨e⟩

theorem padic_small (p : ℕ) [Fact p.Prime] : ‖(p : PadicAlgCl p)‖ < 1 := by
  simpa only [map_natCast] using
    (norm_algebraMap' (PadicAlgCl p) (p : ℚ_[p])).trans_lt Padic.norm_p_lt_one

end CatLib.Frobenius.External.Companion
