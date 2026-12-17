/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:39:55 +08:00
-/
module

public import CatLib.HopfAlgebra.YetterDrinfeld.ColinearSquare
public import CatLib.HopfAlgebra.YetterDrinfeld.Reconstruct

/-! # The compatibility condition on the reconstructed action (EGNO 7.15.3)

Colinearity of the crossing gives the antipode-free equation on all
coefficients of finite comodules. By reconstruction these exhaust K, even
when K itself is infinite dimensional.
-/

@[expose] public section
noncomputable section
namespace CatLib.YetterDrinfeld

open CategoryTheory MonoidalCategory FiniteRightComodule
open scoped TensorProduct ModuleCat
set_option backward.isDefEq.respectTransparency false

universe u
variable (k K : Type u) [Field k] [Ring K] [HopfAlgebra k K]
local notation "C" => FiniteRightComodule k (Coopposite K)

variable (Z X : FiniteRightComodule k (Coopposite K)) (ρ : K →ₐ[k] Module.End k Z.obj)

/-- Express a candidate inverse half-braiding in vector spaces. -/
def onTensors (f : (X ⊗ Z).obj →ₗ[k] (Z ⊗ X).obj) :
    X.obj ⊗[k] Z.obj →ₗ[k] Z.obj ⊗[k] X.obj :=
  (tensorEquiv Z X).toLinearMap ∘ₗ f ∘ₗ (tensorEquiv X Z).symm.toLinearMap

private theorem diagonal_coact (t : Z.obj ⊗[k] X.obj) :
    (tensorEquiv Z X).toLinearMap.lTensor K
        ((Z ⊗ X).leftCoaction.coact ((tensorEquiv Z X).symm t)) =
      diagonal k K Z.leftCoaction X.leftCoaction t := by
  induction t with
  | tmul z x => exact tensorEquiv_leftCoact Z X z x
  | add t s ht hs => simp only [map_add, ht, hs]

private theorem colinear_tmul_iff (f : (X ⊗ Z).obj →ₗ[k] (Z ⊗ X).obj) (x : X.obj) (z : Z.obj) :
    let t := (tensorEquiv X Z).symm (x ⊗ₜ[k] z)
    let F := onTensors k K Z X f
    f.lTensor K ((X ⊗ Z).leftCoaction.coact t) = (Z ⊗ X).leftCoaction.coact (f t) ↔
      F.lTensor K (LeftCoaction.combine (X.leftCoaction.coact x) (Z.leftCoaction.coact z)) =
        diagonal k K Z.leftCoaction X.leftCoaction (F (x ⊗ₜ[k] z)) := by
  dsimp only
  have hinj : Function.Injective ((tensorEquiv Z X).toLinearMap.lTensor K) :=
    (TensorProduct.congr (LinearEquiv.refl k K) (tensorEquiv Z X)).injective
  rw [← hinj.eq_iff, tensor_leftCoact, ← diagonal_coact]
  simp only [onTensors, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, LinearMap.lTensor_comp]
  rfl

/-- Colinearity of a crossing is precisely the equality of the two sides
of the Yetter–Drinfeld condition evaluated on the coefficient leg of X. -/
theorem colinear_iff (f : (X ⊗ Z).obj →ₗ[k] (Z ⊗ X).obj)
    (hf : ∀ x z, onTensors k K Z X f (x ⊗ₜ[k] z) =
      actFirst k K ρ z (X.leftCoaction.coact x)) :
    (∀ t, f.lTensor K ((X ⊗ Z).leftCoaction.coact t) = (Z ⊗ X).leftCoaction.coact (f t)) ↔
      ∀ (x : X.obj) (z : Z.obj),
        (lhs k K Z.leftCoaction.coact ρ z).rTensor X.obj (X.leftCoaction.coact x) =
        (rhs k K Z.leftCoaction.coact ρ z).rTensor X.obj (X.leftCoaction.coact x) := by
  have e (x : X.obj) (z : Z.obj) := by
    have h := colinear_tmul_iff k K Z X f x z
    dsimp only at h
    rw [← (TensorProduct.assoc k K Z.obj X.obj).symm.injective.eq_iff,
      crossing_after_coact k K Z.leftCoaction X.leftCoaction ρ _ hf,
      hf, coact_after_crossing] at h
    exact h
  constructor
  · intro h x z
    exact ((e x z).mp (h _)).symm
  · intro h t
    obtain ⟨t, rfl⟩ := (tensorEquiv X Z).symm.surjective t
    induction t with
    | tmul x z => exact (e x z).mpr (h x z).symm
    | add t s ht hs => simp only [map_add, ht, hs]

/-- The action obtained from the inverse half-braiding satisfies (7.48). -/
theorem action_compatible (M : Center C) :
    Compatible k K M.1.leftCoaction.coact (action k (Coopposite K) M) := by
  rw [compatible_iff]
  intro z
  apply LinearMap.ext
  intro a
  obtain ⟨X, φ, x, ha⟩ := exists_coefficient k (Coopposite K) a
  have h := (colinear_iff k K M.1 X (action k (Coopposite K) M)
    (linear (M.2.β X).inv) (gamma_apply k (Coopposite K) M X)).mp
      (map_leftCoact (M.2.β X).inv) x z
  apply_fun finiteRational.contract (K ⊗[k] M.1.obj) φ at h
  rw [finiteRational.contract_rTensor, finiteRational.contract_rTensor] at h
  have e : a = finiteRational.contract K φ (X.leftCoaction.coact x) := ha
  rw [e]
  exact h

end CatLib.YetterDrinfeld
