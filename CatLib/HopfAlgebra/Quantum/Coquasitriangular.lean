/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:44:50 +08:00
-/
module

public import CatLib.HopfAlgebra.PrimeDimensionLemmas
public import CatLib.HopfAlgebra.FiniteComodule
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Mathlib.RingTheory.Coalgebra.TensorProduct

/-! # Coquasitriangular Hopf algebras (EGNO 8.3.19)

Convolution in the two arguments uses the tensor product coalgebra. In particular,
the identity for interchanging products is `R ⋆ m = mᵒᵖ ⋆ R` after inclusion of
the scalar values into the Hopf algebra. No finite-dimensionality is required.
-/

@[expose] public section
noncomputable section
namespace CatLib
open Coalgebra TensorProduct WithConv

variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H]
local notation "Forms" => WithConv (H ⊗[k] H →ₗ[k] k)

/-- The universal bilinear form of a coquasitriangular Hopf algebra. The order in
the right argument is reversed, as in the coproduct identity for a universal R. -/
structure CoquasitriangularStructure where
  /-- The antipode is bijective in the convention of EGNO 5.3.10. -/
  antipode_bijective : HasBijectiveAntipode k H
  /-- The convolution-invertible R-form. -/
  R : Formsˣ
  mul_right (l g : H) :
    toConv (R.val.ofConv.comp ((TensorProduct.mk k H H).flip (l * g))) =
      toConv (R.val.ofConv.comp ((TensorProduct.mk k H H).flip g)) *
      toConv (R.val.ofConv.comp ((TensorProduct.mk k H H).flip l))
  mul_left (g h : H) :
    toConv (R.val.ofConv.comp (TensorProduct.mk k H H (g * h))) =
      toConv (R.val.ofConv.comp (TensorProduct.mk k H H g)) *
      toConv (R.val.ofConv.comp (TensorProduct.mk k H H h))
  interchange :
    toConv ((Algebra.linearMap k H).comp R.val.ofConv) * toConv (LinearMap.mul' k H) =
      toConv (TensorProduct.lift (LinearMap.mul k H).flip) *
        toConv ((Algebra.linearMap k H).comp R.val.ofConv)

namespace CoquasitriangularStructure

variable {k H}

/-- Cotriangularity is convolution inversion by transposition. -/
def IsCotriangular (q : CoquasitriangularStructure k H) : Prop :=
  q.R.val * toConv (q.R.val.ofConv.comp (TensorProduct.comm k H H).toLinearMap) = 1

/-- On a spanning set of group-like elements, the corrected cotriangularity test
of EGNO 8.3.22 reduces to a product of two scalars in opposite orders. -/
theorem isCotriangular_iff_of_span (q : CoquasitriangularStructure k H)
    {G : Type*} (v : G → H) (hv : ∀ x, IsGroupLikeElem k (v x))
    (hs : Submodule.span k (Set.range v) = ⊤) :
    q.IsCotriangular ↔ ∀ a b, q.R.val (v a ⊗ₜ[k] v b) * q.R.val (v b ⊗ₜ[k] v a) = 1 := by
  unfold IsCotriangular
  have test (a b : G) :
      (q.R.val * toConv (q.R.val.ofConv.comp (TensorProduct.comm k H H).toLinearMap)).ofConv
          (v a ⊗ₜ[k] v b) =
        q.R.val (v a ⊗ₜ[k] v b) * q.R.val (v b ⊗ₜ[k] v a) := by
    simp [LinearMap.convMul_apply, (hv a).comul_eq_tmul_self, (hv b).comul_eq_tmul_self]
  have unit (a b : G) : (1 : Forms).ofConv (v a ⊗ₜ[k] v b) = 1 := by
    simp [(hv a).counit_eq_one, (hv b).counit_eq_one]
  constructor
  · intro h a b
    rw [← test, h, unit]
  · intro h
    apply WithConv.ext
    apply TensorProduct.ext
    apply LinearMap.ext_on_range hs
    intro a
    apply LinearMap.ext_on_range hs
    intro b
    exact (test a b).trans ((h a b).trans (unit a b).symm)

/-- EGNO 8.3.22 on the basis of a group algebra. This applies to the linear
extension of a bicharacter once it is given as a coquasitriangular structure. -/
theorem groupAlgebra_isCotriangular_iff {G : Type*} [Group G]
    (q : CoquasitriangularStructure k (MonoidAlgebra k G)) :
    q.IsCotriangular ↔ ∀ a b : G,
      q.R.val (MonoidAlgebra.of k G a ⊗ₜ[k] MonoidAlgebra.of k G b) *
      q.R.val (MonoidAlgebra.of k G b ⊗ₜ[k] MonoidAlgebra.of k G a) = 1 := by
  refine q.isCotriangular_iff_of_span (MonoidAlgebra.of k G)
    (fun x => MonoidAlgebra.isGroupLikeElem_of x) ?_
  have hs : Set.range (MonoidAlgebra.of k G) =
      {x : MonoidAlgebra k G | IsGroupLikeElem k x} := by
    ext x
    exact MonoidAlgebra.isGroupLikeElem_iff_mem_range_of.symm
  rw [hs, MonoidAlgebra.span_isGroupLikeElem]

section Coactions
variable {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

/-- The corrected left-comodule crossing on underlying vector spaces (p. 201).
Flip the coactions first, so that the coefficient from the second input is the
first argument of R. -/
def leftCrossing (q : CoquasitriangularStructure k H)
    (ρ : LeftCoaction k H V) (σ : LeftCoaction k H W) : V ⊗[k] W →ₗ[k] W ⊗[k] V :=
  contractLeft _ q.R.val.ofConv ∘ₗ (TensorProduct.tensorTensorTensorComm k H W H V).toLinearMap ∘ₗ
    TensorProduct.map σ.coact ρ.coact ∘ₗ (TensorProduct.comm k V W).toLinearMap

theorem leftCrossing_tmul (q : CoquasitriangularStructure k H)
    (ρ : LeftCoaction k H V) (σ : LeftCoaction k H W) {x x' : V} {y y' : W} {a b : H}
    (hx : ρ.coact x = a ⊗ₜ[k] x') (hy : σ.coact y = b ⊗ₜ[k] y') :
    q.leftCrossing ρ σ (x ⊗ₜ[k] y) = q.R.val (b ⊗ₜ[k] a) • (y' ⊗ₜ[k] x') := by
  simp [leftCrossing, hx, hy]

end Coactions
section Commutative
variable (k) (A : Type*) [CommRing A] [HopfAlgebra k A]
local notation "U" => (1 : WithConv (A ⊗[k] A →ₗ[k] k))

private theorem unit_left (x : A) :
    toConv ((U).ofConv.comp (TensorProduct.mk k A A x)) =
      counit (R := k) x • (1 : WithConv (A →ₗ[k] k)) := by
  ext y
  simp [smul_eq_mul, mul_comm]

private theorem unit_right (x : A) :
    toConv ((U).ofConv.comp ((TensorProduct.mk k A A).flip x)) =
      counit (R := k) x • (1 : WithConv (A →ₗ[k] k)) := by
  ext y
  simp [smul_eq_mul]

/-- EGNO 8.3.21. The product of the counits on a commutative Hopf algebra. -/
def ofCommutative : CoquasitriangularStructure k A where
  antipode_bijective := by
    have h : Function.Involutive (HopfAlgebra.antipode k (A := A)) := by
      intro a
      have hs := PrimeDimension.antipode_sq_of_commute k A (fun _ _ => Commute.all _ _)
      rw [pow_two] at hs
      exact LinearMap.congr_fun hs a
    exact h.bijective
  R := 1
  mul_right l g := by
    simp only [Units.val_one, unit_right, Bialgebra.counit_mul]
    rw [smul_mul_assoc, one_mul, smul_smul, mul_comm]
  mul_left g h := by
    simp only [Units.val_one, unit_left, Bialgebra.counit_mul]
    rw [smul_mul_assoc, one_mul, smul_smul]
  interchange := by
    have hu : toConv ((Algebra.linearMap k A).comp (U).ofConv) =
        (1 : WithConv (A ⊗[k] A →ₗ[k] A)) := by
      ext x y
      simp
    simp only [Units.val_one, hu, one_mul, mul_one]
    ext x y
    simp

theorem ofCommutative_isCotriangular : (ofCommutative k A).IsCotriangular := by
  change U * toConv ((U).ofConv.comp (TensorProduct.comm k A A).toLinearMap) = 1
  rw [one_mul]
  ext x y
  simp [smul_eq_mul, mul_comm]

end Commutative
end CoquasitriangularStructure
end CatLib
