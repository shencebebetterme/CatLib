/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Restriction
public import CatLib.FusionCategory.Center.WindingOne
public import CatLib.NumberTheory.FixedIntegers

/-! # Center recognition from the vacuum and twist spectrum

S. Palcoux, *Noncommutative Grothendieck rings of complex fusion
categories: rank 7*, Theorems 9.2–9.3, compares the twenty-nine
dimensions and twists. Here we work with the vacuum column of the
normalized matrix, i.e. the dimensions divided by the spherical global
dimension. All Galois, integrality, unitarity and braid constraints are
derived for that actual center.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification
open CategoryTheory MonoidalCategory FusionCenter Matrix
open scoped goldenRatio Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

namespace Modular

abbrev Label := Fin 29
abbrev Vector := Label → ℂ

/-- The target columns of `60 S` in the label order of Appendix B. -/
def col (j : Fin 7) : Vector := fun i => (scaledS i j : ℂ)

/-- The modular constraints on the center. The only specified matrix
entries belong to the vacuum column. -/
structure Datum where
  S : Matrix Label Label ℂ
  z : ℂ
  prim : IsPrimitiveRoot z 60
  emb : (φ : ℂ) = 1 + z^12 + z^48
  vacuum : ∀ i, 60 * S i 0 = col 0 i
  symm : ∀ i j, S i j = S j i
  unitary : Sᴴ * S = 1
  st : S * diagonal (fun i => (z ^ twistExponent i)⁻¹) * S =
    diagonal (fun i => z ^ twistExponent i) * S * diagonal (fun i => z ^ twistExponent i)
  integral : ∀ i j, IsIntegral ℤ (S i j / S i 0)
  galois : ∀ σ : ℂ ≃ₐ[ℚ] ℂ, ∃ π : Equiv.Perm Label, ∃ ε : Label → ℂ,
    (∀ i, ε i = 1 ∨ ε i = -1) ∧
    (∀ i j, σ (S j i) = ε i * S j (π i)) ∧
    (∀ i, σ (σ (z ^ twistExponent i)) = z ^ twistExponent (π i))

namespace Datum

variable (a : Datum)

def t : Vector := fun i => a.z ^ twistExponent i

/-- The desired row at a twist-one label. -/
def Column (j : Fin 7) : Prop := ∀ i, 60 * a.S i (twistOne j) = col j i

theorem column0 : a.Column 0 := a.vacuum

theorem orth (i j : Label) :
    ∑ k, conj (a.S k i) * a.S k j = if i = j then 1 else 0 := by
  simpa only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,Complex.star_def] using
    congrArg (fun B : Matrix Label Label ℂ => B i j) a.unitary

theorem braid (i j : Label) :
    ∑ k, (a.S i k * (a.t k)⁻¹) * a.S k j = a.t i * a.S i j * a.t j := by
  have h := congrArg (fun B : Matrix Label Label ℂ => B i j) a.st
  rw [Matrix.mul_apply,Matrix.mul_diagonal,Matrix.diagonal_mul] at h
  simpa only [Matrix.mul_diagonal,t] using h

end Datum
end Modular

attribute [local instance] centerRigid fusionCategory_center
variable {D : Type*} [Category* D] [FusionCategory ℂ D]

/-- Vacuum column and twists only, for a numbered spherical center. -/
structure HeckeSpectrum (D : Type*) [Category* D] [FusionCategory ℂ D] where
  p : PivotalStructure D
  spherical : p.IsSpherical
  e : Fin 29 ≃ SimpleClass (Center D)
  unit : e 0 = fusionUnitClass ℂ
  z : ℂ
  prim : IsPrimitiveRoot z 60
  emb : (φ : ℂ) = 1 + z^12 + z^48
  vacuum : ∀ i, 60 * sphericalS p spherical (e i) (e 0) = Modular.col 0 i
  twists : ∀ i, twistScalar ℂ (ribbonCenterOfSpherical ℂ p spherical) (e i) = z ^ twistExponent i

namespace HeckeSpectrum

variable (h : HeckeSpectrum D)
local notation "R" => ribbonCenterOfSpherical ℂ h.p h.spherical
local notation "S₀" => sphericalS h.p h.spherical

/-- The arithmetic constraints used in recognizing the center from the spectrum. -/
def datum : Modular.Datum := by
  let := SimpleClass.fintype ℂ D
  let := Fintype.ofEquiv (Fin 29) h.e
  refine {
    S := Matrix.of fun i j => S₀ (h.e i) (h.e j)
    z := h.z
    prim := h.prim
    emb := h.emb
    vacuum := h.vacuum
    symm := fun i j => congrArg (· / _) (sMatrix_swap R (h.e i) (h.e j))
    unitary := ?_
    st := ?_
    integral := ?_
    galois := ?_ }
  · ext i j
    have a := congrArg (fun B : Matrix (SimpleClass (Center D)) _ ℂ => B (h.e i) (h.e j))
      (centerNormalizedS_unitary h.p h.spherical R (centerBraidingTwist_induced h.p))
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,
      Matrix.of_apply,h.e.injective.eq_iff] at a ⊢
    rw [← h.e.sum_comp] at a
    exact a
  · ext i j
    have a := congrArg (fun B : Matrix (SimpleClass (Center D)) _ ℂ => B (h.e i) (h.e j))
      (centerNormalizedS_twistRelation h.p h.spherical R (centerBraidingTwist_induced h.p))
    rw [Matrix.mul_apply,← h.e.sum_comp,Matrix.mul_diagonal,Matrix.diagonal_mul] at a
    rw [Matrix.mul_apply,Matrix.mul_diagonal,Matrix.diagonal_mul]
    simp only [Matrix.mul_diagonal,Matrix.of_apply,h.twists] at a ⊢
    exact a
  · intro i j
    let := FusionCategory.ofExisting ℂ (Center D)
    have a := grothendieck_character_isIntegral (hopfLinkCharacter R (h.e i))
      (GrothendieckRing.of (h.e j).rep)
    rw [hopfLinkCharacter_simple] at a
    simp only [Matrix.of_apply,sphericalS,centerNormalizedS,h.unit]
    rw [sMatrix_swap R _ (fusionUnitClass ℂ),ModularDimension.sMatrix_vacuum]
    rw [div_div_div_cancel_right₀ (sphericalGlobalDimension_ne_zero h.p h.spherical)]
    exact a
  · intro σ
    obtain ⟨π,ε,sign,c,m⟩ := centerHopf_galois_permutation h.p h.spherical R
      (centerBraidingTwist_induced h.p) σ.toRingEquiv
    refine ⟨h.e.trans (π.trans h.e.symm),ε ∘ h.e,fun i => sign _,?_,?_⟩
    · intro i j
      simp only [Matrix.of_apply,Equiv.trans_apply,h.e.apply_symm_apply]
      exact c (h.e i) (h.e j)
    · intro i
      simp only [← h.twists,Equiv.trans_apply,h.e.apply_symm_apply]
      exact centerSquaredTwistSymmetry h.p h.spherical R (centerBraidingTwist_induced h.p)
        σ.toRingEquiv _ _ (m (h.e i))

end HeckeSpectrum
end CatLib.MoritaClassification
