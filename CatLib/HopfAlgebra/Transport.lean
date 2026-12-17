/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 19:35:10 +08:00
-/
module

public import Mathlib.RingTheory.Bialgebra.Equiv
public import Mathlib.RingTheory.HopfAlgebra.Convolution

/-! # Antipodes and bialgebra maps (EGNO §§5.3, 5.3.12)

For any bialgebra homomorphism between Hopf algebras, the composites with
the antipodes are two convolution inverses of the same map. Thus a bialgebra
isomorphism automatically identifies the antipodes. If only one side is a
Hopf algebra, the antipode transports across the isomorphism.
-/

@[expose] public section
noncomputable section
namespace CatLib

open HopfAlgebra WithConv
open scoped RingTheory.LinearMap

variable {k A B : Type*} [CommSemiring k] [Semiring A] [Semiring B]

section Naturality
variable [HopfAlgebra k A] [HopfAlgebra k B]

/-- A bialgebra homomorphism between Hopf algebras commutes with the antipodes. -/
theorem antipode_bialgHom (f : A →ₐc[k] B) (a : A) :
    antipode k (f a) = f (antipode k a) := by
  let pre := f.toCoalgHom.convPrecomp (A := B)
  let post := f.toAlgHom.convPostcomp (C := A)
  have left : pre (toConv (antipode k)) * pre (toConv LinearMap.id) = 1 := by
    rw [← map_mul, LinearMap.antipode_mul_id, map_one]
  have right : post (toConv LinearMap.id) * post (toConv (antipode k)) = 1 := by
    rw [← map_mul, LinearMap.id_mul_antipode, map_one]
  have eq : pre (toConv LinearMap.id) = post (toConv LinearMap.id) := rfl
  rw [eq] at left
  exact congrArg (fun g => g.ofConv a) (left_inv_eq_right_inv left right)

/-- In particular, no extra compatibility with antipodes is needed on the
bialgebra equivalences used for Hopf reconstruction. -/
theorem antipode_bialgEquiv (e : A ≃ₐc[k] B) (a : A) :
    antipode k (e a) = e (antipode k a) :=
  antipode_bialgHom e.toBialgHom a

end Naturality

section Transport
variable [Bialgebra k A] [HopfAlgebra k B]

/-- Pull back the Hopf structure from `B` while retaining the given bialgebra
structure on `A`. The antipode is `e⁻¹ ∘ S ∘ e`. -/
@[instance_reducible] def transportHopfAlgebra (e : A ≃ₐc[k] B) : HopfAlgebra k A := by
  letI : HopfAlgebraStruct k A :=
    { antipode := e.symm.toLinearMap ∘ₗ antipode k ∘ₗ e.toLinearMap }
  apply HopfAlgebra.ofSurjective e.symm.toBialgHom e.symm.surjective
  intro b
  change e.symm (antipode k b) = e.symm (antipode k (e (e.symm b)))
  rw [BialgEquiv.apply_symm_apply]

/-- The transported antipode, evaluated before applying the equivalence. -/
theorem transportHopfAlgebra_antipode (e : A ≃ₐc[k] B) (a : A) :
    letI := transportHopfAlgebra e
    antipode k a = e.symm (antipode k (e a)) := rfl

end Transport
end CatLib
