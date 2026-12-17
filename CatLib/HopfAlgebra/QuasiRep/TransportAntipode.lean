/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:18:52 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.QuasiHopf

/-! # Transporting a quasi-antipode through an algebra isomorphism

For a strict isomorphism `e : A ≃ₐ[k] B` of quasi-bialgebras the
quasi-antipode on `A` is obtained by pulling back all three coordinates.
The two contraction lemmas only use that `e` is multiplicative.
-/

@[expose] public section
noncomputable section
namespace CatLib
open TensorProduct QuasiBialgebra
variable {k A B : Type*} [Field k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]

namespace QuasiBialgebra
variable (e : A ≃ₐ[k] B) {f g h : A →ₗ[k] A} {F G H : B →ₗ[k] B}

/-- If `e` intertwines two pairs of maps, it commutes with the contraction
`x ⊗ y ↦ f x * g y` on arbitrary two-tensors. -/
theorem map_contract (hf : ∀ a, e (f a) = F (e a)) (hg : ∀ a, e (g a) = G (e a))
    (t : A ⊗[k] A) :
    e (contract f g t) = contract F G (TensorProduct.map e.toLinearMap e.toLinearMap t) := by
  induction t using TensorProduct.inductionOn with
  | add _ _ u v => simp only [map_add, u, v]
  | tmul x y => simp [hf, hg]

/-- Three-map version, with the tensor associated as `x ⊗ (y ⊗ z)`. -/
theorem map_contractThree (hf : ∀ a, e (f a) = F (e a)) (hg : ∀ a, e (g a) = G (e a))
    (hh : ∀ a, e (h a) = H (e a)) (t : A ⊗[k] (A ⊗[k] A)) :
    e (contractThree f g h t) = contractThree F G H
      (TensorProduct.map e.toLinearMap (TensorProduct.map e.toLinearMap e.toLinearMap) t) := by
  induction t using TensorProduct.inductionOn with
  | add _ _ u v => simp only [map_add, u, v]
  | tmul x y =>
    simp only [contractThree, LinearMap.comp_apply, map_tmul, LinearMap.mul'_apply,
      map_mul, hf, map_contract e hg hh, AlgEquiv.toLinearMap_apply]
end QuasiBialgebra

namespace QuasiAntipode
variable {Q : QuasiBialgebra k A} {R : QuasiBialgebra k B} (s : QuasiAntipode R)
    (e : A ≃ₐ[k] B)

/-- Pull back the antipode as `op(e⁻¹) ∘ S ∘ e`. -/
def pullbackS : A →ₐ[k] Aᵐᵒᵖ :=
  (AlgHom.op e.symm.toAlgHom).comp (s.S.comp e.toAlgHom)

/-- Transport all quasi-antipode data. The two distinguished elements
are `e.symm s.α` and `e.symm s.β`. -/
def pullback
    (counit : ∀ a, R.counit (e a) = Q.counit a)
    (delta : ∀ a, TensorProduct.map e.toLinearMap e.toLinearMap (Q.delta a) = R.delta (e a))
    (assoc : TensorProduct.map e.toLinearMap (TensorProduct.map e.toLinearMap e.toLinearMap)
      Q.associator.val = R.associator.val) : QuasiAntipode Q := by
  have S : ∀ a, e (unopAntipode (s.pullbackS e) a) = unopAntipode s.S (e a) :=
    fun a => e.apply_symm_apply _
  have l : ∀ a, e (LinearMap.mulLeft k (e.symm s.α) a) = LinearMap.mulLeft k s.α (e a) :=
    fun a => by simp
  have r (b : B) : ∀ a, e (LinearMap.mulRight k (e.symm b) a) = LinearMap.mulRight k b (e a) :=
    fun a => by simp
  have Si : ∀ a, e (((LinearMap.mulRight k (e.symm s.α)).comp (unopAntipode (s.pullbackS e))) a) =
      ((LinearMap.mulRight k s.α).comp (unopAntipode s.S)) (e a) := by
    intro a
    rw [LinearMap.comp_apply, r, S, LinearMap.comp_apply]
  have inv : TensorProduct.map e.toLinearMap (TensorProduct.map e.toLinearMap e.toLinearMap)
      (Q.associator⁻¹).val = (R.associator⁻¹).val := by
    let m := Algebra.TensorProduct.map e.toAlgHom
      (Algebra.TensorProduct.map e.toAlgHom e.toAlgHom)
    have u : Units.map m.toMonoidHom Q.associator = R.associator := Units.ext assoc
    exact congrArg Units.val (map_inv (Units.map m.toMonoidHom) Q.associator |>.trans
      (congrArg Inv.inv u))
  refine ⟨s.pullbackS e, e.symm s.α, e.symm s.β, ?_, ?_, ?_, ?_⟩
  · intro a
    apply e.injective
    rw [map_contract e S l, delta, s.eval_identity, counit, map_smul, e.apply_symm_apply]
  · intro a
    apply e.injective
    rw [map_contract e (r _) S, delta, s.coeval_identity, counit, map_smul, e.apply_symm_apply]
  · apply e.injective
    rw [map_contractThree e (r _) S l, assoc, s.triangle, map_one]
  · apply e.injective
    rw [map_contractThree e Si (r _) S, inv, s.triangle_inv, map_one]

end QuasiAntipode
end CatLib
