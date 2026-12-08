module

public import CatLib.FusionRing.RankThree.Arithmetic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.IsAlgClosed.Classification

/-! # Galois orbits of rank-three dimension characters

Distinct characters of the self-dual presentation are orthogonal for
the basis pairing. Two characters moved by a field automorphism must
belong to the same orbit, since four independent vectors do not fit in
the three-dimensional character space.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankThree.Parameters

open Matrix
open scoped Matrix

variable {F : Type*} [Field F]

/-- Equations for a normalized character over a field. -/
structure CharacterEquations (P : Parameters) (a : Fin 3 → F) : Prop where
  unit : a 0 = 1
  xx : a 1 ^ 2 = 1 + P.m * a 1 + P.k * a 2
  yy : a 2 ^ 2 = 1 + P.l * a 1 + P.n * a 2
  xy : a 1 * a 2 = P.k * a 1 + P.l * a 2

theorem CharacterEquations.map {P : Parameters} {a : Fin 3 → F} (ha : P.CharacterEquations a)
    (σ : F ≃+* F) : P.CharacterEquations (σ ∘ a) := by
  have {x y : F} (e : x = y) := congrArg σ e
  exact ⟨by simpa using this ha.unit, by simpa using this ha.xx,
    by simpa using this ha.yy, by simpa using this ha.xy⟩

/-- Orthogonality for the signed presentation of the sphericalization. The
four structure constants can be arbitrary elements of the coefficient field. -/
theorem rankThreeCharacter_orthogonal {k l m n : F} {a b : Fin 3 → F}
    (au : a 0 = 1) (axx : a 1 ^ 2 = 1 + m*a 1 + k*a 2)
    (ayy : a 2 ^ 2 = 1 + l*a 1 + n*a 2) (axy : a 1*a 2 = k*a 1 + l*a 2)
    (bu : b 0 = 1) (bxx : b 1 ^ 2 = 1 + m*b 1 + k*b 2)
    (byy : b 2 ^ 2 = 1 + l*b 1 + n*b 2) (bxy : b 1*b 2 = k*b 1 + l*b 2) (hn : a ≠ b) :
    a ⬝ᵥ b = 0 := by
  have eq1 : (a 1 - b 1) * (a ⬝ᵥ b) = 0 := by
    rw [dotProduct, Fin.sum_univ_three, au, bu]
    linear_combination b 1 * axx - a 1 * bxx + b 2 * axy - a 2 * bxy
  have eq2 : (a 2 - b 2) * (a ⬝ᵥ b) = 0 := by
    rw [dotProduct, Fin.sum_univ_three, au, bu]
    linear_combination b 2 * ayy - a 2 * byy + b 1 * axy - a 1 * bxy
  by_contra h
  have e1 := sub_eq_zero.mp ((mul_eq_zero.mp eq1).resolve_right h)
  have e2 := sub_eq_zero.mp ((mul_eq_zero.mp eq2).resolve_right h)
  exact hn (funext fun i => by fin_cases i <;> first | exact au.trans bu.symm | exact e1 | exact e2)

/-- Different characters are orthogonal for the self-dual basis pairing. -/
theorem CharacterEquations.orthogonal {P : Parameters} {a b : Fin 3 → F}
    (ha : P.CharacterEquations a) (hb : P.CharacterEquations b) (hn : a ≠ b) :
    a ⬝ᵥ b = 0 :=
  rankThreeCharacter_orthogonal ha.unit ha.xx ha.yy ha.xy hb.unit hb.xx hb.yy hb.xy hn

/-- Rank three allows only one nonsingleton Galois orbit of nonisotropic
characters. If one automorphism moves both, one of its powers identifies them. -/
theorem CharacterEquations.conjugate_of_moved {P : Parameters} {a b : Fin 3 → F}
    (ha : P.CharacterEquations a) (hb : P.CharacterEquations b)
    (na : a ⬝ᵥ a ≠ 0) (nb : b ⬝ᵥ b ≠ 0)
    (σ : F ≃+* F) (sa : σ ∘ a ≠ a) (sb : σ ∘ b ≠ b) :
    ∃ τ : F ≃+* F, τ ∘ a = b := by
  classical
  by_contra! h
  let v : Fin 4 → Fin 3 → F := ![a, σ ∘ a, b, σ ∘ b]
  have ab : a ≠ b := h (RingEquiv.refl F)
  have asb : a ≠ σ ∘ b := by
    intro eq
    apply h σ.symm
    funext i
    simpa [Function.comp_def] using congrArg σ.symm (congrFun eq i)
  have sasb : σ ∘ a ≠ σ ∘ b := fun eq => ab (funext fun i => σ.injective (congrFun eq i))
  have inj : Function.Injective v := by
    intro i j eq
    fin_cases i <;> fin_cases j <;> simp_all [v, Ne.symm sa, Ne.symm sb, Ne.symm ab,
      Ne.symm asb, Ne.symm sasb, h σ, Ne.symm (h σ)]
  have eq (i : Fin 4) : P.CharacterEquations (v i) := by
    fin_cases i <;> first | exact ha | exact ha.map σ | exact hb | exact hb.map σ
  have mapDot (z : Fin 3 → F) : (σ ∘ z) ⬝ᵥ (σ ∘ z) = σ (z ⬝ᵥ z) := by simp [dotProduct]
  have nz (i : Fin 4) : v i ⬝ᵥ v i ≠ 0 := by
    fin_cases i
    · exact na
    · exact (mapDot a).symm ▸ (map_ne_zero σ).mpr na
    · exact nb
    · exact (mapDot b).symm ▸ (map_ne_zero σ).mpr nb
  have li : LinearIndependent F v := by
    apply Fintype.linearIndependent_iff.mpr
    intro g e j
    have t := congrArg (fun z => z ⬝ᵥ v j) e
    simp only [sum_dotProduct, smul_dotProduct, zero_dotProduct, smul_eq_mul] at t
    rw [Finset.sum_eq_single j] at t
    · exact (mul_eq_zero.mp t).resolve_right (nz j)
    · intro i _ ij
      rw [(eq i).orthogonal (eq j) (fun h => ij (inj h)), mul_zero]
    · simp
  have hi := li.fintype_card_le_finrank
  simp at hi

end CatLib.RankThree.Parameters

namespace CatLib.RankThree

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

end CatLib.RankThree
