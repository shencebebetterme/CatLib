/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 11:58:03 +08:00
-/
module

public import Mathlib.RingTheory.Localization.Away.AdjoinRoot
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Algebra.Group.Units.Equiv

/-! # The affine group of units of a finite-dimensional algebra

For an associative `k`-algebra `E`, the units are the principal open
`D(det Lₓ)` in its affine space, where `Lₓ` denotes left multiplication.
For every commutative `k`-algebra `S`, this open represents `(S ⊗[k] E)ˣ`.
In particular the construction also works for noncommutative `E`.
-/

@[expose] public section
noncomputable section
namespace CatLib
open scoped TensorProduct
open MvPolynomial
set_option backward.isDefEq.respectTransparency false

namespace UnitsAlgebra

variable (k : Type*) [Field k] (E : Type*) [Ring E] [Algebra k E] [Module.Finite k E]

/-- Coordinates in the chosen basis of `E`. -/
abbrev Index := Fin (Module.finrank k E)

/-- Polynomial coordinates on the ambient vector space. -/
abbrev PolynomialRing := MvPolynomial (Index k E) k

variable {E} {R S : Type*} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]

/-- Coordinates of an element after extension of scalars to `R`. -/
def coefficient (x : R ⊗[k] E) (i : Index k E) : R :=
  ((Module.finBasis k E).baseChange R).repr x i

/-- Coordinates commute with base change of the coefficient ring. -/
theorem coefficient_map (f : R →ₐ[k] S) (x : R ⊗[k] E) (i : Index k E) :
    coefficient k (Algebra.TensorProduct.map f (AlgHom.id k E) x) i = f (coefficient k x i) := by
  induction x using TensorProduct.inductionOn with
  | tmul r a => simp [coefficient]
  | add x y hx hy => simp only [map_add,coefficient,Finsupp.add_apply] at *; rw [hx,hy]

/-- Matrix entries of left multiplication commute with scalar extension. -/
theorem leftMulMatrix_map (f : R →ₐ[k] S) (x : R ⊗[k] E) :
    f.mapMatrix (Algebra.leftMulMatrix ((Module.finBasis k E).baseChange R) x) =
      Algebra.leftMulMatrix ((Module.finBasis k E).baseChange S)
        (Algebra.TensorProduct.map f (AlgHom.id k E) x) := by
  ext i j
  change f (Algebra.leftMulMatrix ((Module.finBasis k E).baseChange R) x i j) = _
  simp only [Algebra.leftMulMatrix_eq_repr_mul,Module.Basis.baseChange_apply]
  have h := coefficient_map k f (x * (1 ⊗ₜ[k] Module.finBasis k E j)) i
  rw [map_mul,Algebra.TensorProduct.map_tmul,map_one,AlgHom.id_apply] at h
  exact h.symm

/-- Equality at all coordinates identifies two elements of `R ⊗[k] E`. -/
theorem ext_coeff {x y : R ⊗[k] E}
    (h : ∀ i, coefficient k x i = coefficient k y i) : x = y :=
  ((Module.finBasis k E).baseChange R).ext_elem h

variable (E)

/-- The element whose coordinates are the variables `Xᵢ`. -/
def generic : PolynomialRing k E ⊗[k] E :=
  ((Module.finBasis k E).baseChange (PolynomialRing k E)).equivFun.symm X

@[simp] theorem coefficient_generic (i : Index k E) :
    coefficient k (generic k E) i = X i :=
  congrFun (((Module.finBasis k E).baseChange (PolynomialRing k E)).equivFun.apply_symm_apply X) i

/-- The localization denominator `det(L_generic)`. -/
def determinant : PolynomialRing k E :=
  (Algebra.leftMulMatrix ((Module.finBasis k E).baseChange (PolynomialRing k E))
    (generic k E)).det

/-- Invertibility after any specialization is exactly invertibility of the determinant. -/
theorem isUnit_determinant_iff (f : PolynomialRing k E →ₐ[k] S) :
    IsUnit (f (determinant k E)) ↔
      IsUnit (Algebra.TensorProduct.map f (AlgHom.id k E) (generic k E)) := by
  rw [determinant,AlgHom.map_det]
  rw [leftMulMatrix_map k f (generic k E),← Matrix.isUnit_iff_isUnit_det,
    Algebra.leftMulMatrix_apply,LinearMap.isUnit_toMatrix_iff,Algebra.lmul_isUnit_iff]

/-- Evaluating the generic element at the coordinates of `x` recovers `x`. -/
theorem eval_generic (x : S ⊗[k] E) :
    Algebra.TensorProduct.map (aeval (coefficient k x)) (AlgHom.id k E) (generic k E) = x := by
  apply ext_coeff k
  intro i
  rw [coefficient_map,coefficient_generic,aeval_X]

end UnitsAlgebra

/-- The coordinate ring of `Eˣ` is the localization `k[Xᵢ, det(L_X)⁻¹]`. -/
abbrev UnitsAlgebra (k : Type*) [Field k] (E : Type*) [Ring E] [Algebra k E]
    [Module.Finite k E] := Localization.Away (UnitsAlgebra.determinant k E)

namespace UnitsAlgebra

variable (k : Type*) [Field k] (E : Type*) [Ring E] [Algebra k E] [Module.Finite k E]
    (S : Type*) [CommRing S] [Algebra k S]

theorem finitePresentation : Algebra.FinitePresentation k (UnitsAlgebra k E) := inferInstance
theorem finiteType : Algebra.FiniteType k (UnitsAlgebra k E) := inferInstance
theorem formallySmooth : Algebra.FormallySmooth k (UnitsAlgebra k E) := inferInstance

/-- The coordinate functions `xᵢ` on the principal open. -/
def universal (i : Index k E) : UnitsAlgebra k E :=
  algebraMap (PolynomialRing k E) _ (X i)

variable {S}

/-- An invertible element with coefficients in `S` defines an `S`-point. -/
def evaluate (u : (S ⊗[k] E)ˣ) : UnitsAlgebra k E →ₐ[k] S :=
  IsLocalization.Away.liftAlgHom (determinant k E) (f := aeval (coefficient k u.val))
    ((isUnit_determinant_iff k E _).mpr (by rw [eval_generic]; exact u.isUnit))

@[simp] theorem evaluate_universal (u : (S ⊗[k] E)ˣ) (i : Index k E) :
    evaluate k E u (universal k E i) = coefficient k u.val i := by
  rw [evaluate,universal,IsLocalization.Away.liftAlgHom_apply,IsLocalization.Away.lift_eq]
  exact aeval_X (coefficient k u.val) i

/-- An `S`-point gives an actual unit in the algebra `S ⊗[k] E`. -/
def point (p : UnitsAlgebra k E →ₐ[k] S) : (S ⊗[k] E)ˣ :=
  let f := p.comp (IsScalarTower.toAlgHom k (PolynomialRing k E) (UnitsAlgebra k E))
  ((isUnit_determinant_iff k E f).mp
    ((IsLocalization.Away.algebraMap_isUnit (determinant k E) (S := UnitsAlgebra k E)).map p)).unit

@[simp] theorem coefficient_point (p : UnitsAlgebra k E →ₐ[k] S) (i : Index k E) :
    coefficient k (point k E p).val i = p (universal k E i) := by
  unfold point
  dsimp only [IsUnit.unit_spec]
  rw [coefficient_map,coefficient_generic]
  rfl

/-- Maps out of the localization agree when they agree on the coordinates. -/
theorem hom_ext {p q : UnitsAlgebra k E →ₐ[k] S}
    (h : ∀ i, p (universal k E i) = q (universal k E i)) : p = q := by
  apply IsLocalization.algHom_ext (Submonoid.powers (determinant k E))
  apply MvPolynomial.algHom_ext
  exact h

variable (S)

/-- The functor of points of `D(det Lₓ)` is `S ↦ (S ⊗[k] E)ˣ`. -/
def pointsEquiv : (UnitsAlgebra k E →ₐ[k] S) ≃ (S ⊗[k] E)ˣ where
  toFun := point k E
  invFun := evaluate k E
  left_inv p := hom_ext k E fun i => by rw [evaluate_universal,coefficient_point]
  right_inv u := Units.ext (ext_coeff k fun i => by rw [coefficient_point,evaluate_universal])

variable {S} {T : Type*} [CommRing T] [Algebra k T]

/-- A change of coefficient ring acts on the represented unit by `f ⊗ id`. -/
theorem point_comp (f : S →ₐ[k] T) (p : UnitsAlgebra k E →ₐ[k] S) :
    Units.map (Algebra.TensorProduct.map f (AlgHom.id k E)).toMonoidHom (point k E p) =
      point k E (f.comp p) := by
  apply Units.ext
  apply ext_coeff k
  intro i
  change coefficient k (Algebra.TensorProduct.map f (AlgHom.id k E) _) i = _
  rw [coefficient_map,coefficient_point,coefficient_point]
  rfl

/-- The inverse coordinates are regular functions on the same open set. -/
def inverse (i : Index k E) : UnitsAlgebra k E :=
  coefficient k (point k E (AlgHom.id k _)).inv i

theorem apply_inverse (p : UnitsAlgebra k E →ₐ[k] S) (i : Index k E) :
    p (inverse k E i) = coefficient k (point k E p).inv i := by
  have h := congrArg Units.inv (point_comp k E p (AlgHom.id k _))
  unfold inverse
  rw [← coefficient_map]
  exact congrArg (fun x => coefficient k x i) h

/-- The ordinary `k`-points of the principal open are exactly `Eˣ`. -/
def equiv : (UnitsAlgebra k E →ₐ[k] k) ≃ Eˣ :=
  (pointsEquiv k E k).trans (Units.mapEquiv (Algebra.TensorProduct.lid k E).toMulEquiv).toEquiv

variable {E}

/-- Evaluation of the universal unit at the given invertible element `u`. -/
def specialize (u : Eˣ) : UnitsAlgebra k E →ₐ[k] k := (equiv k E).symm u

@[simp] theorem equiv_specialize (u : Eˣ) : equiv k E (specialize k u) = u :=
  (equiv k E).apply_symm_apply u

/-- Ordinary coordinates of `x` in the chosen basis of `E`. -/
def coords (x : E) (i : Index k E) : k := (Module.finBasis k E).repr x i

@[simp] theorem specialize_universal (u : Eˣ) (i : Index k E) :
    specialize k u (universal k E i) = coords k u.val i := by
  change evaluate k E _ _ = _
  rw [evaluate_universal]
  change coefficient k ((1 : k) ⊗ₜ[k] u.val) i = _
  simp [coefficient,coords]

@[simp] theorem specialize_inverse (u : Eˣ) (i : Index k E) :
    specialize k u (inverse k E i) = coords k u.inv i := by
  rw [apply_inverse]
  change coefficient k (point k E (evaluate k E _)).inv i = _
  rw [show ∀ v : (k ⊗[k] E)ˣ, point k E (evaluate k E v) = v from (pointsEquiv k E k).right_inv]
  change coefficient k ((1 : k) ⊗ₜ[k] u.inv) i = _
  simp [coefficient,coords]

variable (E)

/-- The rational point corresponding to the multiplicative identity. -/
def identity : UnitsAlgebra k E →ₐ[k] k := specialize k (1 : Eˣ)

@[simp] theorem equiv_identity : equiv k E (identity k E) = 1 := equiv_specialize k _

/-- The determinant is nonzero since the identity gives a rational point. -/
theorem determinant_ne_zero : determinant k E ≠ 0 := by
  let u := (1 : (k ⊗[k] E)ˣ)
  have h := (isUnit_determinant_iff k E (aeval (coefficient k u.val))).mpr
    (by rw [eval_generic]; exact u.isUnit)
  intro eq
  rw [eq,map_zero] at h
  exact h.ne_zero rfl

/-- The open set is integral, even when `E` has zero divisors. -/
theorem isDomain : IsDomain (UnitsAlgebra k E) :=
  Localization.Away.isDomain (determinant_ne_zero k E)

end UnitsAlgebra
end CatLib
