/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:59:17 +08:00
-/
module

public import CatLib.HopfAlgebra.Representation.TensorPower
public import CatLib.HopfAlgebra.Representation.Laws
public import CatLib.LinearAlgebra.TensorPowerSites

/-! # Intertwiners on adjacent tensor factors

For a representation of a bialgebra, an intertwiner on the tensor square
can be inserted at any pair of adjacent sites of any tensor power. -/

@[expose] public section
noncomputable section
namespace Hopf
open scoped TensorProduct
open TensorPower TensorProduct
set_option backward.isDefEq.respectTransparency false
variable {k A V : Type*} [CommRing k] [Semiring A] [Bialgebra k A]
  [AddCommGroup V] [Module k V] {n : ℕ}

theorem isRepHom_lastFactorEquiv (ρ : A →ₐ[k] Module.End k V) (n : ℕ) :
    IsRepHom (tensorRep (tensorPowerRep ρ n) ρ) (tensorPowerRep ρ (n+1))
      (lastFactorEquiv k V n).toLinearMap := by
  intro x
  ext v
  simp [tensorPowerRep, LinearEquiv.conjAlgEquiv_apply]

private theorem adjacent_cast (i : Fin n) (X : Module.End k (V ⊗[k] V)) :
    adjacentOperator k V (n+2) i.castSucc X ∘ₗ (lastFactorEquiv k V (n+1)).toLinearMap =
      (lastFactorEquiv k V (n+1)).toLinearMap ∘ₗ
        TensorProduct.map (adjacentOperator k V (n+1) i X) LinearMap.id := by
  refine TensorProduct.ext' fun u v => ?_
  induction u using PiTensorProduct.induction_on with
  | smul_tprod c f =>
    have h : i.castSucc ≠ i.succ := by simp [Fin.ext_iff]
    have h' := Fin.castSucc_injective _ |>.ne h
    simp only [← smul_tmul', map_smul, LinearMap.comp_apply, LinearEquiv.coe_coe,
      lastFactorEquiv_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
      adjacentOperator_tprod i.castSucc h' rfl rfl,
      Fin.snoc_castSucc]
    rw [adjacentOperator_tprod (n := n+1) i h rfl rfl X f]
    congr 1
    generalize X _ = z
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, add_tmul, hx, hy]
    | tmul x y => simp only [insertTwo_tmul, lastFactorEquiv_tmul, Fin.snoc_update]
  | add u v hu hv => simp only [add_tmul, map_add, hu, hv]

private theorem adjacent_last (X : Module.End k (V ⊗[k] V)) (n : ℕ) :
    let e := (TensorProduct.congr (lastFactorEquiv k V n) (LinearEquiv.refl k V)).trans
      (lastFactorEquiv k V (n+1))
    adjacentOperator k V (n+2) (Fin.last n) X ∘ₗ e.toLinearMap =
      e.toLinearMap ∘ₗ ((TensorProduct.assoc k (⨂[k]^n V) V V).symm.toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id X ∘ₗ (TensorProduct.assoc k (⨂[k]^n V) V V).toLinearMap) := by
  dsimp only
  refine TensorProduct.ext' fun u w => ?_
  induction u using TensorProduct.inductionOn with
  | add u v hu hv => simp only [add_tmul, map_add, hu, hv]
  | tmul u v =>
    induction u using PiTensorProduct.induction_on with
    | add u v hu hv => simp only [add_tmul, map_add, hu, hv]
    | smul_tprod c f =>
      have h : (Fin.last n).castSucc ≠ Fin.last (n+1) := Fin.castSucc_ne_last _
      simp only [← smul_tmul', map_smul, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.trans_apply, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
        lastFactorEquiv_tmul, TensorProduct.assoc_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
        adjacentOperator_tprod (Fin.last n) h rfl rfl, Fin.snoc_castSucc, Fin.snoc_last]
      congr 1
      generalize X _ = z
      induction z using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add, tmul_add, hx, hy]
      | tmul x y =>
        simp only [insertTwo_tmul, TensorProduct.assoc_symm_tmul, TensorProduct.congr_tmul,
          LinearEquiv.refl_apply, lastFactorEquiv_tmul, ← Fin.snoc_update, Fin.update_snoc_last]

private theorem transport {W : Type*} [AddCommMonoid W] [Module k W]
    {ρ : A →ₐ[k] Module.End k W} {σ : A →ₐ[k] Module.End k V}
    {e : W ≃ₗ[k] V} (he : IsRepHom ρ σ e.toLinearMap) {X : Module.End k W}
    (hX : IsRepHom ρ ρ X) {Y : Module.End k V}
    (h : Y ∘ₗ e.toLinearMap = e.toLinearMap ∘ₗ X) : IsRepHom σ σ Y := by
  have eq : Y = (e.toLinearMap ∘ₗ X) ∘ₗ e.symm.toLinearMap := by
    rw [← h, LinearMap.comp_assoc]
    ext v
    simp
  rw [eq]
  exact (he.comp hX).comp he.symm

/-- The local intertwiner criterion for an action on a tensor power. -/
theorem IsRepHom.adjacentOperator {ρ : A →ₐ[k] Module.End k V}
    {X : Module.End k (V ⊗[k] V)} (hX : IsRepHom (tensorRep ρ ρ) (tensorRep ρ ρ) X)
    (i : Fin (n-1)) : IsRepHom (tensorPowerRep ρ n) (tensorPowerRep ρ n)
      (TensorPower.adjacentOperator k V n i X) := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    cases n with
    | zero => exact i.elim0
    | succ n =>
      change Fin (n+1) at i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · let e := (TensorProduct.congr (lastFactorEquiv k V n) (LinearEquiv.refl k V)).trans
          (lastFactorEquiv k V (n+1))
        have he : IsRepHom (tensorRep (tensorRep (tensorPowerRep ρ n) ρ) ρ)
            (tensorPowerRep ρ (n+2)) e.toLinearMap :=
          (isRepHom_lastFactorEquiv ρ (n+1)).comp
            ((isRepHom_lastFactorEquiv ρ n).tensor (IsRepHom.id ρ))
        have ha := isRepHom_assoc (tensorPowerRep ρ n) ρ ρ
        have hx := ha.symm.comp (((IsRepHom.id (tensorPowerRep ρ n)).tensor hX).comp ha)
        apply transport (W := ((⨂[k]^n V) ⊗[k] V) ⊗[k] V) (e := e) he hx
        exact adjacent_last X n
      · exact transport (isRepHom_lastFactorEquiv ρ (n+1))
          ((ih j).tensor (IsRepHom.id ρ)) (adjacent_cast j X)

end Hopf
