/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:07:49 +08:00
-/
module

public import CatLib.HopfAlgebra.Functions.Characters
public import CatLib.HopfAlgebra.Functions.Tangent
public import CatLib.HopfAlgebra.Transport

/-! # Finite commutative Hopf algebras in characteristic zero (EGNO 5.9.3)

The canonical finite group is the group of algebra characters with convolution
multiplication. Evaluation is a bialgebra isomorphism, so the antipode corresponds
to pullback by inversion. Uniqueness up to group isomorphism follows from
`FiniteFunctions.recover`, independently of the hypotheses on the field.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteFunctions

open Module WithConv FiniteDual
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

section Evaluation
variable (k H : Type*) [Field k] [Ring H] [Bialgebra k H]
  [Finite (WithConv (H →ₐ[k] k))]

/-- For a bialgebra with finite character monoid, evaluating functions on its
points respects comultiplication by the definition of convolution. -/
def evaluation : H →ₐc[k] (WithConv (H →ₐ[k] k) → k) := by
  let E : H →ₐ[k] (WithConv (H →ₐ[k] k) → k) := AlgHom.pi fun x => x.ofConv
  refine BialgHom.ofAlgHom E ?_ ?_
  · apply AlgHom.ext
    intro a
    rfl
  · apply AlgHom.ext
    intro a
    apply tensor_ext
    intro x y
    change pair (ev k x) (ev k y)
      (TensorProduct.map E.toLinearMap E.toLinearMap (Coalgebra.comul a)) =
        pair (ev k x) (ev k y) (Coalgebra.comul (E a))
    rw [comul_apply]
    change _ = (x*y) a
    rw [mul_apply]
    generalize Coalgebra.comul (R := k) a = t
    induction t with
    | tmul b c => rfl
    | add u v hu hv => simp only [map_add, hu, hv]

@[simp] theorem evaluation_apply (a : H) (x : WithConv (H →ₐ[k] k)) :
    evaluation k H a x = x a := rfl

end Evaluation

variable (k H : Type*) [Field k] [CommRing H] [HopfAlgebra k H]
    [FiniteDimensional k H] [CharZero k] [IsAlgClosed k]

theorem evaluation_injective : Function.Injective (evaluation k H) := by
  intro a b h
  by_contra hab
  obtain ⟨χ, hχ⟩ := character_separates (k := k) (a-b) (sub_ne_zero.mpr hab)
  exact hχ ((map_sub χ a b).trans (sub_eq_zero.mpr (congrFun h (toConv χ))))

/-- The number of points equals the dimension of the coordinate algebra. -/
theorem card_characters : Nat.card (WithConv (H →ₐ[k] k)) = finrank k H := by
  let := Fintype.ofFinite (WithConv (H →ₐ[k] k))
  apply le_antisymm card_characters_le
  have h := LinearMap.finrank_le_finrank_of_injective
    (f := (evaluation k H).toAlgHom.toLinearMap) (evaluation_injective k H)
  rwa [finrank_pi, ← Nat.card_eq_fintype_card] at h

theorem evaluation_bijective : Function.Bijective (evaluation k H) := by
  let := Fintype.ofFinite (WithConv (H →ₐ[k] k))
  have dim : finrank k H = finrank k (WithConv (H →ₐ[k] k) → k) := by
    rw [finrank_pi, ← Nat.card_eq_fintype_card, card_characters]
  exact ⟨evaluation_injective k H, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (evaluation k H).toAlgHom.toLinearMap) dim).mp (evaluation_injective k H)⟩

/-- EGNO 5.9.3. Every finite-dimensional commutative Hopf algebra over an
algebraically closed field of characteristic zero is the algebra of functions
on its finite group of characters, with the usual bialgebra operations. -/
def classification : H ≃ₐc[k] (WithConv (H →ₐ[k] k) → k) :=
  BialgEquiv.ofBijective (evaluation k H) (evaluation_bijective k H)

@[simp] theorem classification_apply (a : H) (x : WithConv (H →ₐ[k] k)) :
    classification k H a x = x a := rfl

theorem classification_antipode (a : H) (x : WithConv (H →ₐ[k] k)) :
    classification k H (HopfAlgebra.antipode k a) x = classification k H a x⁻¹ := by
  rw [← antipode_bialgEquiv, antipode_apply]

end CatLib.FiniteFunctions
