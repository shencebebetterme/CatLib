/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 01:30:19 +08:00
-/
module

public import CatLib.HopfAlgebra.Indicators.InvariantWords
public import CatLib.HopfAlgebra.Indicators.IntegerPower
public import CatLib.HopfAlgebra.Indicators.PartialTrace

/-! # Removing a regular tensor factor from a space of invariants -/

@[expose] public section
noncomputable section
namespace CatLib.HopfIndicator
open CategoryTheory MonoidalCategory FiniteModuleRep FusionCenter FusionCenter.PivotalPair
open HopfAlgebra Coalgebra WithConv IntegralPairing
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

universe u
variable {k H : Type u} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
local notation "C" => FiniteModuleRep k H

/-- A separating coefficient whose orbit functional is a dual integral.
Both the regular representation and its dual admit such coefficients. -/
structure IntegralCoefficient (X : FiniteModuleRep k H) where
  t : H
  ht : t ∈ leftIntegrals (Bialgebra.counitAlgHom k H)
  q : X.V
  p : Module.Dual k X.V
  sep : ∀ x : X.V, (∀ h : H, p (X.ρ h x) = 0) → x = 0
  integral : toConv (p ∘ₗ X.eval q) ∈ leftIntegrals (dualCounit k H)
  norm : p (X.ρ t q) = 1

namespace IntegralCoefficient
variable {X : FiniteModuleRep k H} (d : IntegralCoefficient X) (W : FiniteModuleRep k H)

def extract (Y : FiniteModuleRep k H) : (Y ⟶ X) →ₗ[k] Module.Dual k Y.V where
  toFun f := d.p ∘ₗ f.hom.hom
  map_add' _ _ := LinearMap.ext fun _ => map_add d.p _ _
  map_smul' c _ := LinearMap.ext fun _ => map_smul d.p c _

theorem extract_injective (Y : FiniteModuleRep k H) :
    Function.Injective (d.extract Y) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f h
  apply hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply d.sep
  intro b
  rw [← f.comm]
  exact LinearMap.congr_fun h _

include d in
theorem dim_le :
    Module.finrank k (W ⊗ X).invariants ≤ Module.finrank k W.V := by
  let e := (tensorLeftHomLinearEquiv k (𝟙_ (C)) W (FiniteModuleRep.dual W) X).trans (invariantEquiv _)
  have h := LinearMap.finrank_le_finrank_of_injective (d.extract_injective (FiniteModuleRep.dual W ⊗ 𝟙_ (C)))
  rw [← e.finrank_eq]
  refine h.trans_eq ?_
  rw [Subspace.dual_finrank_eq]
  exact ((FiniteModuleRep.forget k H).mapIso (ρ_ (FiniteModuleRep.dual W))).toLinearEquiv.finrank_eq.trans
    (Subspace.dual_finrank_eq (K := k) (V := W.V))

def cut : (W ⊗ X).invariants →ₗ[k] W.V :=
  (slice k W.V X.V d.p).comp (W ⊗ X).invariants.subtype

def lift : W.V →ₗ[k] (W ⊗ X).invariants :=
  ((W ⊗ X).ρ d.t ∘ₗ (TensorProduct.mk k W.V X.V).flip d.q).codRestrict _ (by
    intro w h
    change (W ⊗ X).ρ h ((W ⊗ X).ρ d.t (w ⊗ₜ[k] d.q)) = _
    rw [← Module.End.mul_apply,← map_mul,d.ht,map_smul]
    rfl)

theorem cut_lift (w : W.V) : d.cut W (d.lift W w) = w := by
  let r := ℛ k d.t
  have h := contract_leftIntegral k H d.integral r
  have e : ∑ i ∈ r.index, d.p (X.ρ (r.right i) d.q) • r.left i = 1 := by
    change ∑ i ∈ r.index, d.p (X.ρ (r.right i) d.q) • r.left i =
      d.p (X.ρ d.t d.q) • (1 : H) at h
    rwa [d.norm,one_smul] at h
  change slice k W.V X.V d.p ((tensor W X).ρ d.t (w ⊗ₜ[k] d.q)) = _
  rw [tensor_ρ_apply_tmul,← r.eq,map_sum,map_sum]
  have v := congrArg (fun h : H => W.ρ h w) e
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,map_one,
    Module.End.one_apply] at v
  exact v

def equiv : W.V ≃ₗ[k] (W ⊗ X).invariants :=
  LinearEquiv.ofBijective (d.lift W) (by
    have inj := Function.LeftInverse.injective (show Function.LeftInverse (d.cut W)
      (d.lift W) from d.cut_lift W)
    exact ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (le_antisymm (LinearMap.finrank_le_finrank_of_injective inj) (d.dim_le W))).mp inj⟩)

theorem equiv_symm (w : (W ⊗ X).invariants) : (d.equiv W).symm w = d.cut W w := by
  obtain ⟨y,rfl⟩ := (d.equiv W).surjective w
  exact ((d.equiv W).symm_apply_apply y).trans (d.cut_lift W y).symm

def remove {Y : FiniteModuleRep k H} (g : W ⊗ X ≅ Y) :
    W.V ≃ₗ[k] (𝟙_ (C) ⟶ Y) :=
  ((d.equiv W).trans (invariantEquiv _).symm).trans (Linear.homCongr k (Iso.refl _) g)

theorem remove_apply {Y : C} (g : W ⊗ X ≅ Y) (w : W.V) :
    (d.remove W g w).hom.hom (1 : k) = g.hom.hom ((W ⊗ X).ρ d.t (w ⊗ₜ[k] d.q)) := by
  let f := (invariantEquiv _).symm (d.equiv W w)
  change (𝟙 _ ≫ f ≫ g.hom).hom.hom (1 : k) = _
  rw [Category.id_comp]
  exact congrArg g.hom.hom (congrArg Subtype.val ((invariantEquiv _).apply_symm_apply _))

theorem remove_symm {Y : C} (g : W ⊗ X ≅ Y) (f : 𝟙_ (C) ⟶ Y) :
    (d.remove W g).symm f = slice k W.V X.V d.p (g.inv.hom.hom (f.hom.hom (1 : k))) := by
  change (d.equiv W).symm (invariantEquiv _ (𝟙 _ ≫ f ≫ g.inv)) = _
  rw [Category.id_comp,equiv_symm]
  rfl

end IntegralCoefficient
end CatLib.HopfIndicator
