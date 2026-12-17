/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:25:22 +08:00
-/
module

public import CatLib.HopfAlgebra.QuantumDouble.UniversalRRelation
public import CatLib.HopfAlgebra.QuantumDouble.Presented

/-! # Uniqueness of the double multiplication

On the fixed ordered tensor coordinates, even the intertwining identity
for elements of the first subalgebra forces the multiplication. Pair the
first leg of the identity in `canonical_intertwiner_expansion` with a
linear extension of a functional on that subalgebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumDouble

open Module WithConv Coalgebra HopfAlgebra
open scoped TensorProduct RingTheory.LinearMap Classical
set_option backward.isDefEq.respectTransparency false

universe u v
variable (k H : Type u) [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
variable {B : Type v} [Ring B] [Algebra k B] (i : H →ₐ[k] B)
    (j : WithConv (Dual k H) →ₐ[k] B)
local notation "D" => WithConv (Dual k H)
local notation "S⁻" => HasBijectiveAntipode.inverse (finite_antipode_bijective k H)

private def pairFirst (ℓ : Dual k B) : B ⊗[k] B →ₗ[k] B :=
  (TensorProduct.lid k B).toLinearMap ∘ₗ ℓ.rTensor B

private theorem pairFirst_tmul (ℓ : Dual k B) (x y : B) :
    pairFirst k ℓ (x ⊗ₜ[k] y) = ℓ x • y := rfl

private theorem pair_canonical (φ : D) (ℓ : Dual k B) (e : ∀ a, ℓ (i a) = φ.ofConv a)
    (c v : H) (u w : B) :
    pairFirst k ℓ ((i c ⊗ₜ[k] u) * (canonicalImage k H i j).val * (i v ⊗ₜ[k] w)) =
      u * j (toConv (φ.ofConv ∘ₗ LinearMap.mulRight k v ∘ₗ LinearMap.mulLeft k c)) * w := by
  let b := Module.finBasis k H
  let d := coordinateBasis k H b
  let ψ := toConv (φ.ofConv ∘ₗ LinearMap.mulRight k v ∘ₗ LinearMap.mulLeft k c)
  let L := LinearMap.mulRight k w ∘ₗ LinearMap.mulLeft k u ∘ₗ j.toLinearMap
  have eq := congrArg L (d.sum_repr ψ)
  rw [canonicalImage_eq_sum k H b]
  simp only [Finset.mul_sum, Finset.sum_mul, map_sum, Algebra.TensorProduct.tmul_mul_tmul,
    pairFirst_tmul, ← map_mul, e]
  simpa only [L, map_sum, map_smul, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply, coordinateBasis_repr, d,
    coordinateBasis_apply, ψ, ofConv_toConv] using eq

/-- The canonical R-matrix forces relation (7.46) from its intertwining
law on the ordinary Hopf subalgebra alone. -/
theorem cross_of_canonical_intertwiner (hi : Function.Injective i)
    (intertwines : ∀ a : H, (canonicalImage k H i j).val * Algebra.TensorProduct.map i i (comul a) =
      Algebra.TensorProduct.map i i (TensorProduct.comm k H H (comul a)) * (canonicalImage k H i j).val)
    (φ : D) (x : H) :
    j φ * i x = OrderedPresentation.ordered i j (cross k H φ x) := by
  obtain ⟨p, hp⟩ := i.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let ℓ := φ.ofConv ∘ₗ p
  have e (a : H) : ℓ (i a) = φ.ofConv a := congrArg φ.ofConv (LinearMap.congr_fun hp a)
  let r := ℛ k x
  let s n := ℛ k (r.left n)
  have eq := congrArg (pairFirst k ℓ) (canonical_intertwiner_expansion k H i _ intertwines x r s)
  have left := pair_canonical k H i j φ ℓ e 1 1 1 (i x)
  have φ1 : toConv (φ.ofConv ∘ₗ LinearMap.mulRight k 1 ∘ₗ LinearMap.mulLeft k 1) = φ := by
    apply WithConv.ext
    ext y
    simp
  simp only [map_one, ← Algebra.TensorProduct.one_def,
    one_mul, φ1] at left
  rw [← left, eq]
  simp only [cross, map_sum, OrderedPresentation.ordered_tmul]
  exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ =>
    (pair_canonical k H i j φ ℓ e (r.right n) (S⁻ ((s n).left m)) (i ((s n).right m)) 1).trans
      (mul_one _)

omit [FiniteDimensional k H] in
theorem left_injective_of_ordered (h : Function.Injective (OrderedPresentation.ordered i j)) :
    Function.Injective i := by
  intro x y eq
  have t : x ⊗ₜ[k] (1 : D) = y ⊗ₜ[k] (1 : D) := h (by simp [OrderedPresentation.ordered_tmul, eq])
  let ev := Module.Dual.eval k H (1 : H) ∘ₗ (WithConv.linearEquiv k (Dual k H)).toLinearMap
  have z := congrArg ((TensorProduct.rid k H).toLinearMap ∘ₗ ev.lTensor H) t
  simpa [ev, LinearMap.convOne_apply] using z

/-- In any ordered realization the unique algebra equivalence is induced
by the two factor inclusions. No coproduct on the target is needed to
state the relation on the first subalgebra. -/
def equivOfCanonicalIntertwiner
    (intertwines : ∀ a : H, (canonicalImage k H i j).val * Algebra.TensorProduct.map i i (comul a) =
      Algebra.TensorProduct.map i i (TensorProduct.comm k H H (comul a)) * (canonicalImage k H i j).val)
    (bij : Function.Bijective (OrderedPresentation.ordered i j)) :
    Presented k H ≃ₐ[k] B :=
  OrderedPresentation.equiv (cross k H) i j
    (cross_of_canonical_intertwiner k H i j (left_injective_of_ordered k H i j bij.1) intertwines) bij

/-- The equivalence fixes every ordered tensor, hence fixes the underlying
vector-space identification that appears in the uniqueness assertion. -/
theorem equivOfCanonicalIntertwiner_ordered
    (intertwines : ∀ a : H, (canonicalImage k H i j).val * Algebra.TensorProduct.map i i (comul a) =
      Algebra.TensorProduct.map i i (TensorProduct.comm k H H (comul a)) * (canonicalImage k H i j).val)
    (bij : Function.Bijective (OrderedPresentation.ordered i j)) (t : H ⊗[k] D) :
    equivOfCanonicalIntertwiner k H i j intertwines bij
      (OrderedPresentation.ordered (OrderedPresentation.left (cross k H)) (OrderedPresentation.right (cross k H)) t)
      = OrderedPresentation.ordered i j t :=
  OrderedPresentation.equiv_ordered _ _ _ _ _ _

/-- In the H-first tensor coordinates the multiplication is uniquely
determined on *all* inputs, including sums of pure tensors. -/
theorem canonical_multiplication_unique
    (intertwines : ∀ a : H, (canonicalImage k H i j).val * Algebra.TensorProduct.map i i (comul a) =
      Algebra.TensorProduct.map i i (TensorProduct.comm k H H (comul a)) * (canonicalImage k H i j).val)
    (bij : Function.Bijective (OrderedPresentation.ordered i j)) (s t : H ⊗[k] D) :
    (LinearEquiv.ofBijective _ bij).symm (OrderedPresentation.ordered i j s * OrderedPresentation.ordered i j t) =
      (orderedEquiv k H).symm (orderedEquiv k H s * orderedEquiv k H t) := by
  let e := equivOfCanonicalIntertwiner k H i j intertwines bij
  let E := (presentationEquiv k H).symm.trans e
  have hs (v : H ⊗[k] D) : E (orderedEquiv k H v) = OrderedPresentation.ordered i j v := by
    induction v with
    | tmul a φ =>
      rw [orderedEquiv_tmul, map_mul, OrderedPresentation.ordered_tmul]
      change e ((presentationEquiv k H).symm (ofAlgebra k H a)) *
        e ((presentationEquiv k H).symm (ofDual k H φ)) = _
      rw [← presentationEquiv_left, ← presentationEquiv_right, AlgEquiv.symm_apply_apply,
        AlgEquiv.symm_apply_apply]
      exact congrArg₂ (· * ·)
        (OrderedPresentation.equiv_left (cross k H) i j _ bij a)
        (OrderedPresentation.equiv_right (cross k H) i j _ bij φ)
    | add x y hx hy => simp only [map_add, hx, hy]
  apply (LinearEquiv.ofBijective _ bij).injective
  rw [LinearEquiv.apply_symm_apply]
  change _ = OrderedPresentation.ordered i j _
  rw [← hs ((orderedEquiv k H).symm _), LinearEquiv.apply_symm_apply, map_mul, hs, hs]

section Quasitriangular

attribute [local instance] dualCopHopfAlgebra
variable {A : Type v} [Ring A] [HopfAlgebra k A] (I : H →ₐc[k] A)
    (J : WithConv (Dual k H) →ₐc[k] A)

/-- For an actual quasitriangular Hopf algebra the required relation
is precisely the axiom on elements of its first Hopf subalgebra. -/
theorem intertwines_of_quasitriangular (q : QuasitriangularStructure k A)
    (hR : q.R = canonicalImage k H I.toAlgHom J.toAlgHom) (a : H) :
    (canonicalImage k H I.toAlgHom J.toAlgHom).val * Algebra.TensorProduct.map I.toAlgHom I.toAlgHom (comul a) =
      Algebra.TensorProduct.map I.toAlgHom I.toAlgHom (TensorProduct.comm k H H (comul a)) *
        (canonicalImage k H I.toAlgHom J.toAlgHom).val := by
  rw [← hR]
  have hcomul : Algebra.TensorProduct.map I.toAlgHom I.toAlgHom (comul a) = comul (R := k) (I a) :=
    CoalgHomClass.map_comp_comul_apply I a
  have swap (t : H ⊗[k] H) : Algebra.TensorProduct.map I.toAlgHom I.toAlgHom (TensorProduct.comm k H H t) =
      Algebra.TensorProduct.comm k A A (Algebra.TensorProduct.map I.toAlgHom I.toAlgHom t) := by
    induction t with
    | tmul x y => rfl
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [swap, hcomul, q.intertwines, mul_assoc, Units.inv_mul, mul_one]

/-- EGNO 8.3.8, uniqueness clause for any competing Hopf multiplication,
written on the common vector space H ⊗ H*. -/
theorem multiplication_of_quasitriangular (q : QuasitriangularStructure k A)
    (hR : q.R = canonicalImage k H I.toAlgHom J.toAlgHom)
    (bij : Function.Bijective (OrderedPresentation.ordered I.toAlgHom J.toAlgHom))
    (s t : H ⊗[k] D) :
    (LinearEquiv.ofBijective _ bij).symm (OrderedPresentation.ordered I.toAlgHom J.toAlgHom s *
      OrderedPresentation.ordered I.toAlgHom J.toAlgHom t) =
      (orderedEquiv k H).symm (orderedEquiv k H s * orderedEquiv k H t) :=
  canonical_multiplication_unique k H I.toAlgHom J.toAlgHom
    (intertwines_of_quasitriangular k H I J q hR) bij s t

end Quasitriangular
end CatLib.QuantumDouble
