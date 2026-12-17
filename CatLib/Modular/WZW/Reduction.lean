/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:52:26 +08:00
-/
module

public import CatLib.Modular.WZW.Charge
public import CatLib.Modular.WZW.Vacuum
public import CatLib.Modular.VerlindePresentation
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Affine reduction of dominant weights

The shifted affine action folds arbitrary dominant weights into the level
alcove with a sign. A point on a wall has a sign-reversing stabilizer.
The normalized Weyl alternants transform by precisely this sign and their
alcove rows form a basis. This supplies the affine-orbit and basis inputs
to the Verlinde presentation in all finite Dynkin types.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open LieTheory.Affine AlternatingFourier Module
open scoped Classical

variable (t : DynkinType) (k : ℕ)

/-- Shift an arbitrary dominant weight by `ρ`, without imposing any level bound. -/
def shiftWeight (a : Fin t.rank → ℕ) : t.levelForm.lattice :=
  t.dynkinCoordinates.symm (fun i => (a i : ℤ) + 1)

@[simp] theorem shiftWeight_val (a : Weight t k) : t.shiftWeight a.val = a.shifted := rfl

/-- The shifted affine orbit relation, with prescribed linear part `w`.
Both endpoints are dominant, even though the Weyl group does not preserve
the dominant cone. -/
def affineRelated (w : t.WeylGroup) (a b : Fin t.rank → ℕ) : Prop :=
  (t.shiftedLevel k : ℝ)⁻¹ •
    ((t.shiftWeight a : Fin t.rank → ℝ) - w.val (t.shiftWeight b)) ∈
      (t.rootPairing ℝ).corootSpan ℤ

/-- Reduction to the level quotient turns the affine relation into ordinary
Weyl conjugacy. -/
theorem affineRelated_iff (w : t.WeylGroup) (a b : Fin t.rank → ℕ) :
    letI := t.levelForm.quotientAction (t.shiftedLevel k)
    let q : t.levelForm.lattice → t.LevelGroup k := Submodule.Quotient.mk
    t.affineRelated k w a b ↔ q (t.shiftWeight a) = w • q (t.shiftWeight b) :=
  (t.levelForm.period (t.base ℝ) _ _ ⟨_, t.levelForm.stable w (t.shiftWeight b)⟩).symm

/-- A regular weight has a unique alcove representative and a unique linear
part for the affine transformation from that representative. -/
theorem affineRelated_unique {a : Fin t.rank → ℕ} {b c : Weight t k} {v w : t.WeylGroup}
    (hb : t.affineRelated k v a b.val) (hc : t.affineRelated k w a c.val) :
    b = c ∧ v = w := by
  have e := ((t.affineRelated_iff k _ _ _).mp hb).symm.trans
    ((t.affineRelated_iff k _ _ _).mp hc)
  exact t.orbit_unique k b c v w ((t.levelForm.period (t.base ℝ) _
    ⟨_,t.levelForm.stable v b.shifted⟩ ⟨_,t.levelForm.stable w c.shifted⟩).mp e)

/-- Every dominant weight either folds into the alcove or is fixed by an
affine reflection of negative sign. -/
theorem affine_reduce (a : Fin t.rank → ℕ) :
    (∃ w, ∃ b : Weight t k, t.affineRelated k w a b.val) ∨
    ∃ w, t.affineRelated k w a a ∧ sign (t.rootPairing ℝ) w = -1 := by
  let P := t.rootPairing ℝ
  let b := t.base ℝ
  let F := t.levelForm
  let κ := t.shiftedLevel k
  let := F.quotientAction κ
  let q : F.lattice → t.LevelGroup k := Submodule.Quotient.mk
  by_cases h : q (t.shiftWeight a) ∈ Set.range (orbit P b F.lattice κ q)
  · obtain ⟨⟨x,w⟩,hx⟩ := h
    obtain ⟨c,rfl⟩ := (t.shiftedEquiv k).surjective x
    exact Or.inl ⟨w,c,(t.affineRelated_iff k w a c.val).mpr hx.symm⟩
  · have nz : (κ : ℝ) ≠ 0 := by exact_mod_cast (t.shiftedLevel_pos k).ne'
    obtain ⟨w,hw,hs⟩ := stabilizer P b F.lattice κ q (F.period b κ) F.stable (fun _ _ => rfl)
      (F.translations κ) (Submodule.Quotient.mk_surjective _) nz ⟨_, h⟩
    exact Or.inr ⟨w,(t.affineRelated_iff k w a a).mpr hw.symm,hs⟩

/-- The Kac–Peterson sum with an arbitrary dominant weight in the second slot. -/
def alternant (a : Fin t.rank → ℕ) (b : Weight t k) : ℂ :=
  weylScale (t.LevelGroup k) t.positiveCount *
    ∑ w : t.WeylGroup, sign (t.rootPairing ℝ) w * Complex.exp
      ((t.levelForm.form (w.val b.shifted) (t.shiftWeight a) / t.shiftedLevel k : ℝ) *
        (2 * (Real.pi : ℂ) * Complex.I))

/-- Evaluation on the open alcove recovers exactly the normalized S rows. -/
theorem alternant_alcove (a : Weight t k) :
    t.alternant k a.val = t.normalizedS k a :=
  funext fun b => t.normalizedS_symmetric k b a

/-- The alternating Weyl sum transforms by the sign of the linear part. -/
theorem alternant_affine (w : t.WeylGroup) (a c : Fin t.rank → ℕ)
    (h : t.affineRelated k w a c) :
    t.alternant k a = sign (t.rootPairing ℝ) w • t.alternant k c := by
  let F := t.levelForm
  let κ := t.shiftedLevel k
  let := F.action
  let := F.quotientAction κ
  let q : F.lattice → t.LevelGroup k := Submodule.Quotient.mk
  let B := levelBicharacter F.form F.symmetric F.lattice κ
  let ε := sign (t.rootPairing ℝ)
  let z := weylScale (t.LevelGroup k) t.positiveCount
  have he : q (t.shiftWeight a) = w • q (t.shiftWeight c) :=
    (t.affineRelated_iff k _ _ _).mp h
  funext b
  change z * kernel B ε (q b.shifted) (q (t.shiftWeight a)) =
    ε w * (z * kernel B ε (q b.shifted) (q (t.shiftWeight c)))
  rw [he, kernel_smul_right B ε (levelBicharacter_invariant F.form F.symmetric F.lattice κ
    (fun _ _ => rfl) (fun w x y => F.invariant w x y)), mul_left_comm]

/-- All wall weights evaluate to zero. -/
theorem alternant_wall (w : t.WeylGroup) (a : Fin t.rank → ℕ)
    (h : t.affineRelated k w a a) (hs : sign (t.rootPairing ℝ) w = -1) :
    t.alternant k a = 0 := by
  have e := t.alternant_affine k w a a h
  rw [hs, neg_smul, one_smul] at e
  funext b
  have f : t.alternant k a b = -t.alternant k a b := congrFun e b
  change t.alternant k a b = 0
  linear_combination (1 / 2 : ℂ) * f

/-- A signed row from the alcove or zero, with no level bound on the input. -/
theorem alternant_reduce (a : Fin t.rank → ℕ) :
    (∃ w, ∃ b : Weight t k, t.affineRelated k w a b.val ∧
      t.alternant k a = sign (t.rootPairing ℝ) w • t.normalizedS k b) ∨
      t.alternant k a = 0 := by
  rcases t.affine_reduce k a with ⟨w,b,h⟩ | ⟨w,h,hs⟩
  · exact Or.inl ⟨w,b,h,by rw [t.alternant_affine k w _ _ h, t.alternant_alcove]⟩
  · exact Or.inr (t.alternant_wall k w _ h hs)

/-- Unitarity of the normalized transform makes the alcove alternants a basis. -/
def alternantBasis : Basis (Weight t k) ℂ (Weight t k → ℂ) :=
  basisOfPiSpaceOfLinearIndependent (Matrix.linearIndependent_row_iff_isUnit.mpr
    (t.normalizedS_isUnit k))

@[simp] theorem alternantBasis_apply (a : Weight t k) :
    t.alternantBasis k a = t.alternant k a.val := by
  rw [alternantBasis, coe_basisOfPiSpaceOfLinearIndependent, t.alternant_alcove]
  rfl

/-! ## Linear reduction on the free vector space of dominant weights -/

open VerlindePresentation

/-- The linear span of shifted affine relations for a family indexed by
the dominant weights. -/
def affineRelations {R : Type*} [AddCommGroup R] [Module ℂ R]
    (V : (Fin t.rank → ℕ) → R) : Submodule ℂ R :=
  relations V (t.affineRelated k) (sign (t.rootPairing ℝ))

/-- Fold formal combinations of dominant weights into the finite alcove.
This definition uses the inverse of the Kac–Peterson transform and needs
no choice of affine Weyl elements. -/
def foldWeights : ((Fin t.rank → ℕ) →₀ ℂ) →ₗ[ℂ] (Weight t k →₀ ℂ) :=
  (t.alternantBasis k).repr.toLinearMap.comp (Finsupp.linearCombination ℂ (t.alternant k))

@[simp] theorem foldWeights_single (a : Fin t.rank → ℕ) :
    t.foldWeights k (Finsupp.single a 1) = (t.alternantBasis k).repr (t.alternant k a) := by
  rw [foldWeights, LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul]
  rfl

theorem foldWeights_affine (w : t.WeylGroup) (a c : Fin t.rank → ℕ)
    (h : t.affineRelated k w a c) :
    t.foldWeights k (Finsupp.single a 1) =
      sign (t.rootPairing ℝ) w • t.foldWeights k (Finsupp.single c 1) := by
  rw [foldWeights_single, foldWeights_single, t.alternant_affine k w _ _ h, map_smul]

theorem foldWeights_alcove (a : Weight t k) :
    t.foldWeights k (Finsupp.single a.val 1) = Finsupp.single a 1 := by
  rw [foldWeights_single, ← t.alternantBasis_apply k a, Basis.repr_self]

theorem foldWeights_regular (w : t.WeylGroup) (a : Fin t.rank → ℕ) (b : Weight t k)
    (h : t.affineRelated k w a b.val) :
    t.foldWeights k (Finsupp.single a 1) = Finsupp.single b (sign (t.rootPairing ℝ) w) := by
  rw [t.foldWeights_affine k w _ _ h, t.foldWeights_alcove, Finsupp.smul_single,
    smul_eq_mul, mul_one]

theorem foldWeights_wall (w : t.WeylGroup) (a : Fin t.rank → ℕ)
    (h : t.affineRelated k w a a) (hs : sign (t.rootPairing ℝ) w = -1) :
    t.foldWeights k (Finsupp.single a 1) = 0 := by
  rw [foldWeights_single, t.alternant_wall k w _ h hs, map_zero]

private theorem affine_dichotomy (a : Fin t.rank → ℕ) :
    (∃ w, ∃ b : Weight t k, t.affineRelated k w a b.val) ∨
    ∃ w, t.affineRelated k w a a ∧ sign (t.rootPairing ℝ) w ≠ 1 := by
  refine (t.affine_reduce k a).imp_right ?_
  rintro ⟨w,h,hw⟩
  exact ⟨w,h,by rw [hw]; norm_num⟩

/-- The affine relations are exactly the kernel of folding. The argument
works before any multiplication on the dominant-weight basis is specified. -/
theorem foldWeights_presentation :
    Function.Surjective (t.foldWeights k) ∧
      LinearMap.ker (t.foldWeights k) = t.affineRelations k (fun a => Finsupp.single a 1) := by
  apply linearPresentation (fun a => Finsupp.single a 1) (t.affineRelated k)
    (sign (t.rootPairing ℝ)) (t.foldWeights k) Subtype.val Finsupp.basisSingleOne
  · simpa only [Finsupp.coe_basisSingleOne] using
      (Finsupp.basisSingleOne (R := ℂ) (ι := Fin t.rank → ℕ)).span_eq
  · exact fun i => (t.foldWeights_alcove k i).trans
      (congrFun Finsupp.coe_basisSingleOne i).symm
  · exact t.foldWeights_affine k
  · exact t.affine_dichotomy k

/-- The vector space on all dominant weights modulo the affine relations
is canonically the vector space on integrable weights. -/
def foldWeightsEquiv :
    (((Fin t.rank → ℕ) →₀ ℂ) ⧸ t.affineRelations k (fun a => Finsupp.single a 1)) ≃ₗ[ℂ]
      (Weight t k →₀ ℂ) :=
  (Submodule.quotEquivOfEq _ _ (t.foldWeights_presentation k).2.symm).trans
    ((t.foldWeights k).quotKerEquivOfSurjective (t.foldWeights_presentation k).1)

@[simp] theorem foldWeightsEquiv_mk (x : (Fin t.rank → ℕ) →₀ ℂ) :
    t.foldWeightsEquiv k (Submodule.Quotient.mk x) = t.foldWeights k x := rfl

/-! ## Normalized character rows -/

/-- Evaluate the normalized Weyl character by dividing by the vacuum row. -/
def character (a : Fin t.rank → ℕ) (b : Weight t k) : ℂ :=
  t.alternant k a b / t.normalizedS k (Weight.vacuum t k) b

theorem character_alcove (a b : Weight t k) :
    t.character k a.val b = t.normalizedS k a b / t.normalizedS k (Weight.vacuum t k) b := by
  rw [character, t.alternant_alcove]

/-- Evaluation at the vacuum recovers the positive quantum dimension. -/
@[simp] theorem character_qdim (a : Weight t k) :
    t.character k a.val (Weight.vacuum t k) = (a.qdim : ℂ) :=
  (t.character_alcove k a _).trans (t.normalizedS_qdim k a)

theorem character_affine (w : t.WeylGroup) (a c : Fin t.rank → ℕ)
    (h : t.affineRelated k w a c) :
    t.character k a = sign (t.rootPairing ℝ) w • t.character k c := by
  funext b
  rw [Pi.smul_apply, character, character, t.alternant_affine k w _ _ h,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_div_assoc]

theorem character_wall (w : t.WeylGroup) (a : Fin t.rank → ℕ)
    (h : t.affineRelated k w a a) (hs : sign (t.rootPairing ℝ) w = -1) :
    t.character k a = 0 := by
  funext b
  rw [character, t.alternant_wall k w _ h hs, Pi.zero_apply, zero_div]

theorem character_vacuum : t.character k (Weight.vacuum t k).val = 1 := by
  funext b
  exact (t.character_alcove k _ b).trans (div_self (t.normalizedS_vacuum_ne_zero k b))

/-- Pointwise normalization by the vacuum row is an invertible linear operation. -/
def divideVacuum : (Weight t k → ℂ) ≃ₗ[ℂ] (Weight t k → ℂ) where
  toFun f b := f b / t.normalizedS k (Weight.vacuum t k) b
  invFun f b := f b * t.normalizedS k (Weight.vacuum t k) b
  map_add' _ _ := funext fun _ => add_div _ _ _
  map_smul' _ _ := funext fun _ => mul_div_assoc _ _ _
  left_inv _ := funext fun b => div_mul_cancel₀ _ (t.normalizedS_vacuum_ne_zero k b)
  right_inv _ := funext fun b => mul_div_cancel_right₀ _ (t.normalizedS_vacuum_ne_zero k b)

/-- The integrable character rows give a basis of the function algebra
on the finite alcove. -/
def characterBasis : Basis (Weight t k) ℂ (Weight t k → ℂ) :=
  (t.alternantBasis k).map (t.divideVacuum k)

@[simp] theorem characterBasis_apply (a : Weight t k) :
    t.characterBasis k a = t.character k a.val := by
  rw [characterBasis, Basis.map_apply, t.alternantBasis_apply]
  rfl

theorem character_ne_zero_iff (a : Fin t.rank → ℕ) :
    t.character k a ≠ 0 ↔ ∃ w, ∃ b : Weight t k, t.affineRelated k w a b.val := by
  constructor
  · intro h
    rcases t.affine_reduce k a with h' | ⟨w,hw,hs⟩
    · exact h'
    · exact (h (t.character_wall k w _ hw hs)).elim
  · rintro ⟨w,b,h⟩
    rw [t.character_affine k w _ _ h, ← t.characterBasis_apply k]
    exact smul_ne_zero ((Group.isUnit w).map (sign (t.rootPairing ℝ))).ne_zero
      ((t.characterBasis k).ne_zero _)

/-! ## The affine relations in a classical character algebra -/

variable {R : Type*} [CommRing R] [Algebra ℂ R]
  (V : (Fin t.rank → ℕ) → R) (π : R →ₐ[ℂ] (Weight t k → ℂ))
  (span : Submodule.span ℂ (Set.range V) = ⊤) (eval : ∀ a, π (V a) = t.character k a)

include span eval

/-- On any spanning family of classical characters with the given evaluations,
the entire kernel consists of shifted affine relations. -/
theorem character_presentation :
    Function.Surjective π ∧ LinearMap.ker π.toLinearMap = t.affineRelations k V := by
  apply presentation V (t.affineRelated k) (sign (t.rootPairing ℝ)) π
    Subtype.val (t.characterBasis k) span
  · exact fun i => (eval i.val).trans (t.characterBasis_apply k i).symm
  · intro w a b h
    rw [eval, eval, t.character_affine k w _ _ h]
  · exact t.affine_dichotomy k

/-- The quotient by the affine relations is the algebra of functions on
the finite level alcove. -/
theorem character_quotient :
    ∃ J : Ideal R, (∀ x, x ∈ J ↔ x ∈ t.affineRelations k V) ∧
      ∃ e : (R ⧸ J) ≃ₐ[ℂ] (Weight t k → ℂ), ∀ x, e (Ideal.Quotient.mk J x) = π x := by
  obtain ⟨onto, ker⟩ := t.character_presentation k V π span eval
  refine ⟨RingHom.ker π, ?_, Ideal.quotientKerAlgEquivOfSurjective onto, fun _ => rfl⟩
  intro x
  rw [← ker]
  rfl

end CatLib.WZW.DynkinType
end
