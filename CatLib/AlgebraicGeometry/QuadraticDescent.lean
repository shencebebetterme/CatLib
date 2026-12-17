/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:12:10 +08:00
-/
module

public import CatLib.AlgebraicGeometry.ParametricDescent
public import CatLib.AlgebraicGeometry.QuadraticOrbits

/-!
# Algebraic coordinates for rigid quadratic structures

We work on the whole zero locus of the quadratic identity. In particular,
invertibility need not be encoded by equations over the algebraic numbers.
The point obtained belongs to the original orbit, so it retains any
additional properties of the orbit.
-/

@[expose] public section
noncomputable section
namespace CatLib.Affine
open MvPolynomial

variable {k V W ι : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] [Fintype ι]

/-- The polynomial functions on a family remain polynomial in any basis. -/
theorem Family.exists_polynomial [FiniteDimensional k V] {X : Type*}
    (v : X → V) (b : Module.Basis ι k V) (a : familyAlgebra k v) :
    ∃ p : MvPolynomial ι k, ∀ x, point k v x a = eval (fun i => b.coord i (v x)) p := by
  obtain ⟨a, ha⟩ := a
  change ∃ p : MvPolynomial ι k, ∀ x, a x = eval (fun i => b.coord i (v x)) p
  induction ha using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨j, rfl⟩ := hf
    let l := (Module.finBasis k V).coord j
    refine ⟨∑ i, MvPolynomial.X i * C (l (b i)), fun x => ?_⟩
    change l (v x) = _
    conv_lhs => rw [← b.sum_repr (v x)]
    simp only [map_sum, map_smul, smul_eq_mul, map_mul, eval_X, eval_C, Module.Basis.coord_apply]
  | algebraMap r => exact ⟨C r, fun x => (eval_C _).symm⟩
  | add x y _ _ hx hy =>
    obtain ⟨p, hp⟩ := hx
    obtain ⟨q, hq⟩ := hy
    exact ⟨p + q, fun i => by rw [Pi.add_apply, map_add, hp, hq]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨p, hp⟩ := hx
    obtain ⟨q, hq⟩ := hy
    exact ⟨p * q, fun i => by rw [Pi.mul_apply, map_mul, hp, hq]⟩

variable [CharZero k]

/-- The scalar equations of the form have algebraic coefficients in the
basis `b`. It suffices to test against a separating family of functionals,
so the target of the equations need not be finite-dimensional. -/
def AlgebraicCoefficients (L : V →ₗ[k] V →ₗ[k] W) (b : Module.Basis ι k V) : Prop :=
  ∀ w : W, (∀ f : W →ₗ[k] k, (∀ i j, f (L (b i) (b j)) ∈ algebraicClosure ℚ k) →
    f w = 0) → w = 0

omit [Fintype ι] in
/-- In particular one can use the coordinates of a basis of the target. -/
theorem algebraicCoefficients_of_basis {κ : Type*} (L : V →ₗ[k] V →ₗ[k] W)
    (b : Module.Basis ι k V) (c : Module.Basis κ k W)
    (h : ∀ a i j, c.coord a (L (b i) (b j)) ∈ algebraicClosure ℚ k) :
    AlgebraicCoefficients L b := by
  intro w hw
  apply c.repr.injective
  rw [map_zero]
  ext a
  exact hw _ (h a)

/-- Specialization preserving algebraic relations preserves a quadratic
identity with algebraic coefficients. -/
theorem AlgebraicCoefficients.specialize {L : V →ₗ[k] V →ₗ[k] W} {b : Module.Basis ι k V}
    (h : AlgebraicCoefficients L b) {v : V} (hv : L v v = 0) {z : ι → k}
    (hz : ∀ p : MvPolynomial ι (algebraicClosure ℚ k),
      aeval (fun i => b.coord i v) p = 0 → aeval z p = 0) :
    L (∑ i, z i • b i) (∑ i, z i • b i) = 0 := by
  apply h
  intro f hf
  let p : MvPolynomial ι (algebraicClosure ℚ k) :=
    ∑ i, ∑ j, X i * X j * C ⟨f (L (b j) (b i)), hf j i⟩
  have e (t : ι → k) : aeval t p = f (L (∑ i, t i • b i) (∑ i, t i • b i)) := by
    simp only [p, map_sum, map_mul, aeval_X, aeval_C, LinearMap.sum_apply, map_smul,
      LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    rfl
  rw [← e]
  apply hz
  rw [e]
  simp only [Module.Basis.coord_apply, b.sum_repr, hv, map_zero]

variable [IsAlgClosed k] [FiniteDimensional k V]
    {B Y T : Type*} [CommRing B] [Algebra k B] [IsDomain B]
    [Algebra.FiniteType k B] [Algebra.FormallySmooth k B]

/-- A parametrized family whose differential solves the entire linearized
quadratic equation contains a representative with number-field entries. -/
theorem Parameters.exists_numberField_quadratic
    (P : Parameters k B Y T) (surj : Function.Surjective P.eval)
    {v : Y → V} {d : T → V} (reg : P.Regular v d)
    (L : V →ₗ[k] V →ₗ[k] W) (hL : ∀ y, L (v y) (v y) = 0)
    (exactness : ∀ z, L z (v P.base) + L (v P.base) z = 0 → ∃ t, d t = z)
    (b : Module.Basis ι k V) (h : AlgebraicCoefficients L b) :
    ∃ K : IntermediateField ℚ k, NumberField K ∧ ∃ y, ∀ i, b.coord i (v y) ∈ K := by
  let X := {z : V // L z z = 0}
  let w : X → V := Subtype.val
  let u : Y → X := fun y => ⟨v y, hL y⟩
  have := familyAlgebra_finiteType k w
  obtain ⟨f, hf, df⟩ := Family.exists_pullback (u := u) (v := w) reg
  have ht : TangentSurjective f (P.eval P.base) := LiftsDualPoints.tangentSurjective
    (liftsDualPoints_of_exact (P := P) (d := d) (u := u) L
      (fun x => x.property) f (hf P.base) df exactness)
  refine exists_numberField_of_tangent (Family.point k w)
    (Family.point_injective k w Subtype.val_injective) (fun x i => b.coord i (w x))
    (Family.exists_polynomial w b) ?_ f (P.eval P.base) ht u ?_
  · intro x z hz
    refine ⟨⟨_, h.specialize x.property hz⟩, ?_⟩
    classical
    funext i
    simp [w, Module.Basis.coord_apply, Finsupp.single_apply]
  · intro q
    obtain ⟨y, rfl⟩ := surj q
    exact ⟨y, hf y⟩

end CatLib.Affine
