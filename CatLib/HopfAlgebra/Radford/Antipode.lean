/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 04:49:44 +08:00
-/
module

public import CatLib.HopfAlgebra.Radford.Coalgebra

/-! # The antipode on Radford coinvariants (EGNO 8.25.3)

The convolution inverse of the projection is `(iπ) ⋆ S`. Uniqueness of inverses
shows at once that it is coinvariant and descends through the projection.
-/

@[expose] public section
noncomputable section
namespace CatLib.RadfordBiproduct
open Coalgebra HopfAlgebra WithConv TensorProduct
open scoped TensorProduct RingTheory.LinearMap

variable {k A K : Type*} [CommSemiring k] [Semiring A] [HopfAlgebra k A]
    [Semiring K] [HopfAlgebra k K] (i : K →ₐc[k] A) (π : A →ₐc[k] K)
    (split : ∀ h : K, π (i h) = h)
local notation "p" => projection i π
local notation "B" => LinearMap.range (projection i π)

/-- The linear operator `T(a) = ∑ i(π(a₁)) S(a₂)`. -/
def antipodeLift : A →ₗ[k] A := (toConv (i.toLinearMap ∘ₗ π.toLinearMap) * toConv (antipode k)).ofConv

theorem antipodeLift_apply {a : A} {ι : Type*} (r : Repr k a ι) :
    antipodeLift i π a = ∑ j ∈ r.index, i (π (r.left j)) * antipode k (r.right j) :=
  r.convMul_apply _ _

/-- The identity and antipode as a unit of the convolution algebra. -/
def idConvUnit (R : Type*) (H : Type*) [CommSemiring R] [Semiring H] [HopfAlgebra R H] :
    (WithConv (H →ₗ[R] H))ˣ :=
  ⟨toConv LinearMap.id, toConv (antipode R), LinearMap.id_mul_antipode, LinearMap.antipode_mul_id⟩

/-- The normalized projection is convolution-invertible, with inverse T. -/
def projectionUnit : (WithConv (A →ₗ[k] A))ˣ := by
  let T := (i.toAlgHom.convPostcomp (C := A)).comp (π.toCoalgHom.convPrecomp (A := K))
  exact idConvUnit k A * (Units.map T.toMonoidHom (idConvUnit k K))⁻¹

private theorem compare_inverse {R S : Type*} [Monoid R] [Monoid S] (f g : R →* S) (u : Rˣ)
    (eq : f u.val = g u.val) : f (↑(u⁻¹) : R) = g (↑(u⁻¹) : R) := by
  have same : Units.map f u = Units.map g u := Units.ext eq
  exact congrArg (fun v : Sˣ => (↑(v⁻¹) : S)) same

include split in
theorem coaction_antipodeLift (a : A) : coaction π (antipodeLift i π a) = antipodeLift i π a ⊗ₜ[k] 1 := by
  let L := (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] K).convPostcomp (C := A)
  let D := (coaction π).convPostcomp (C := A)
  apply congrArg (fun f : WithConv (A →ₗ[k] A ⊗[k] K) => f.ofConv a)
    (compare_inverse D.toMonoidHom L.toMonoidHom (projectionUnit i π) _)
  exact WithConv.ext (LinearMap.ext (coaction_projection i π split))

include split in
theorem antipodeLift_projection (a : A) : antipodeLift i π ((p) a) = antipodeLift i π a := by
  apply invariant_projection i π split (antipodeLift i π)
  let prod := (Bialgebra.mulCoalgHom k A).comp (Coalgebra.TensorProduct.map (CoalgHom.id k A) i.toCoalgHom)
  let eps := (Coalgebra.TensorProduct.rid k k A).toCoalgHom.comp
    (Coalgebra.TensorProduct.map (CoalgHom.id k A) (counitCoalgHom k K))
  have agree : prod.convPrecomp (A := A) (projectionUnit i π).val =
      eps.convPrecomp (A := A) (projectionUnit i π).val := by
    apply WithConv.ext
    ext x h
    change (p) (x * i h) = (p) (counit (R := k) h • x)
    rw [projection_mul_inclusion i π split, map_smul]
  have inv := compare_inverse prod.convPrecomp.toMonoidHom eps.convPrecomp.toMonoidHom
    (projectionUnit i π) agree
  intro x h
  have eq := congrArg (fun f : WithConv (A ⊗[k] K →ₗ[k] A) => f.ofConv (x ⊗ₜ[k] h)) inv
  change antipodeLift i π (x * i h) = antipodeLift i π (counit (R := k) h • x) at eq
  simpa only [map_smul] using eq

/-- The braided antipode on the coinvariants. -/
def coinvariantAntipode : B →ₗ[k] B :=
  ((antipodeLift i π) ∘ₗ (B).subtype).codRestrict B fun b =>
    (mem_range_iff_coaction i π split _).mpr (coaction_antipodeLift i π split b.val)

@[simp] theorem coinvariantAntipode_apply (b : B) :
    (coinvariantAntipode i π split b).val = antipodeLift i π b.val := rfl

/-- Both antipode equations in the projected coalgebra and the ordinary
coinvariant subalgebra, expressed after its injective inclusion in A. -/
theorem coinvariantAntipode_convolution :
    letI := coalgebra i π split
    let j := (B).subtype
    let S := j ∘ₗ coinvariantAntipode i π split
    toConv j * toConv S = 1 ∧ toConv S * toConv j = 1 := by
  let := coalgebra i π split
  let pre := (projectionCoalgHom i π split).convPrecomp (A := A)
  have inj : Function.Injective pre := CoalgHom.convPrecomp_injective (projectionCoalgHom_surjective i π split)
  have first : pre (toConv (B).subtype) = (projectionUnit i π).val := rfl
  have second : pre (toConv ((B).subtype ∘ₗ coinvariantAntipode i π split)) = (projectionUnit i π).inv :=
    WithConv.ext (LinearMap.ext (antipodeLift_projection i π split))
  constructor
  · apply inj
    rw [map_mul, first, second, map_one]
    exact (projectionUnit i π).val_inv
  · apply inj
    rw [map_mul, second, first, map_one]
    exact (projectionUnit i π).inv_val

end CatLib.RadfordBiproduct

