/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 06:05:52 +08:00
-/
module

public import CatLib.Models.FiniteGroupRepresentations.RegularColumns

/-! # Homogeneous vectors for a braiding of Rep(G)

Evaluate the crossing against the regular representation. The first
hexagon makes the coefficient of each group element homogeneous.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteGroupRepresentations
open CategoryTheory MonoidalCategory TannakaDuality.FiniteGroup
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {G : Type} [Group G] [Fintype G]
local notation "RepG" => FDRep ℂ G
local notation "L" => Mon.X (functionAlgebra ℂ G)
local notation "B" => Pi.basisFun ℂ G
namespace Crossing
variable (b : BraidedCategory (FDRep ℂ G)) {V W : FDRep ℂ G}

abbrev cross (V W : RepG) : V ⊗[ℂ] W →ₗ[ℂ] W ⊗[ℂ] V :=
  (@BraidedCategory.braiding _ _ _ b V W).hom.hom.hom.hom

def Degree (g : G) (v : V) : Prop :=
  ∀ (W : RepG) (w : W), cross b V W (v ⊗ₜ[ℂ] w) = W.ρ g w ⊗ₜ[ℂ] v

section
variable (V : FDRep ℂ G)

def orbit (v : V) : L ⟶ V where
  hom := InducedCategory.homMk (ModuleCat.ofHom ((B).constr ℂ (fun g => V.ρ g v)))
  comm g := by
    apply InducedCategory.hom_ext
    apply ModuleCat.hom_ext
    apply (B).ext
    intro x
    change (B).constr ℂ (fun g => V.ρ g v) (leftRegular g (B x)) =
      V.ρ g ((B).constr ℂ (fun g => V.ρ g v) (B x))
    rw [leftRegular_basis, Module.Basis.constr_basis, Module.Basis.constr_basis,map_mul]
    rfl

theorem orbit_apply (v : V) (g : G) :
    (orbit V v).hom.hom.hom (B g) = V.ρ g v := (B).constr_basis ℂ _ _

end

section
variable (U : Type) [AddCommGroup U] [Module ℂ U]

def atIndex (g : G) : (G → ℂ) ⊗[ℂ] U →ₗ[ℂ] U :=
  (TensorProduct.lid ℂ U).toLinearMap.comp ((LinearMap.proj g).rTensor U)

omit [Group G] [Fintype G] in
theorem atIndex_tmul (g : G) (f : G → ℂ) (u : U) :
    atIndex U g (f ⊗ₜ[ℂ] u) = f g • u := rfl

omit [Group G] in
theorem expand (t : (G → ℂ) ⊗[ℂ] U) :
    ∑ g, B g ⊗ₜ[ℂ] atIndex U g t = t := by
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, ha, hb]
  | tmul f u =>
    simp only [atIndex_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul]
    congr 1
    exact (B).sum_repr f

omit [Group G] in
theorem extract (g : G) (f : G → U) :
    atIndex U g (∑ h, B h ⊗ₜ[ℂ] f h) = f g := by
  rw [map_sum, Finset.sum_eq_single g]
  · rw [atIndex_tmul]
    simp
  · intro h _ e
    simp [atIndex_tmul, Pi.basisFun_apply, e.symm]
  · simp

end

def part (g : G) (v : V) : V :=
  atIndex V g (cross b V (L) (v ⊗ₜ[ℂ] B 1))

theorem regular (v : V) :
    cross b V (L) (v ⊗ₜ[ℂ] B 1) = ∑ g, B g ⊗ₜ[ℂ] part b g v :=
  (expand V _).symm

theorem formula (v : V) (w : W) :
    cross b V W (v ⊗ₜ[ℂ] w) = ∑ g : G, W.ρ g w ⊗ₜ[ℂ] part b g v := by
  let p := orbit W w
  have h := congrArg (fun f => f.hom.hom.hom (v ⊗ₜ[ℂ] B 1))
    (@BraidedCategory.braiding_naturality_right _ _ _ b V _ _ p)
  change cross b V W (v ⊗ₜ[ℂ] (orbit W w).hom.hom.hom (B 1)) =
    TensorProduct.map (orbit W w).hom.hom.hom LinearMap.id (cross b V (L) (v ⊗ₜ[ℂ] B 1)) at h
  rw [orbit_apply, map_one, regular] at h
  simp only [map_sum, TensorProduct.map_tmul, orbit_apply, LinearMap.id_apply] at h
  exact h

theorem sum_part (v : V) : ∑ g, part b g v = v := by
  let U : RepG := 𝟙_ (RepG)
  have h := formula b v (W := U) (1 : ℂ)
  have e := @braiding_tensorUnit_right _ _ _ b V
  unfold cross at h
  rw [e] at h
  have t := congrArg (TensorProduct.lid ℂ V) h
  change (TensorProduct.lid ℂ V)
    ((TensorProduct.lid ℂ V).symm ((TensorProduct.rid ℂ V) (v ⊗ₜ[ℂ] (1 : ℂ)))) =
    (TensorProduct.lid ℂ V) (∑ g, (1 : ℂ) ⊗ₜ[ℂ] part b g v) at t
  simpa using t.symm

theorem part_degree (v : V) (g : G) : Degree b g (part b g v) := by
  intro W w
  have h := congrArg (fun f => f.hom.hom.hom (v ⊗ₜ[ℂ] (B 1 ⊗ₜ[ℂ] w)))
    (@BraidedCategory.braiding_tensor_right_hom _ _ _ b V (L) W)
  simp only [Action.comp_hom, Action.associator_inv_hom, Action.associator_hom_hom] at h
  let a := TensorProduct.assoc ℂ (G → ℂ) W V
  change cross b V ((L) ⊗ W) (v ⊗ₜ[ℂ] (B 1 ⊗ₜ[ℂ] w)) =
    a.symm (TensorProduct.map LinearMap.id (cross b V W)
      ((TensorProduct.assoc ℂ (G → ℂ) V W)
        (TensorProduct.map (cross b V (L)) LinearMap.id
          ((TensorProduct.assoc ℂ V (G → ℂ) W).symm (v ⊗ₜ[ℂ] (B 1 ⊗ₜ[ℂ] w)))))) at h
  rw [TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul, LinearMap.id_apply, formula b v (W := (L) ⊗ W), regular] at h
  have eq := congrArg a h
  rw [LinearEquiv.apply_symm_apply] at eq
  have act (s : G) : ((L) ⊗ W).ρ s (B 1 ⊗ₜ[ℂ] w) = B s ⊗ₜ[ℂ] W.ρ s w := by
    change leftRegular s (B 1) ⊗ₜ[ℂ] W.ρ s w = _
    rw [leftRegular_basis, mul_one]
  simp only [a, act, map_sum, TensorProduct.sum_tmul, TensorProduct.assoc_tmul,
    TensorProduct.map_tmul, LinearMap.id_apply] at eq
  change (∑ s : G, (TensorProduct.assoc ℂ (G → ℂ) W V)
      ((B s ⊗ₜ[ℂ] W.ρ s w) ⊗ₜ[ℂ] part b s v)) = _ at eq
  simp only [TensorProduct.assoc_tmul] at eq
  have e := congrArg (atIndex (W ⊗[ℂ] V) g) eq
  rw [extract, extract] at e
  exact e.symm

end Crossing
end CatLib.FiniteGroupRepresentations
