/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 06:08:31 +08:00
-/
module

public import CatLib.Models.FiniteGroupRepresentations.BraidingSupport

/-! # Normal abelian support of a braiding on Rep(G) -/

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

variable {b} {g h : G} {v : V} {w : W}

omit [Fintype G] in
theorem Degree.tensor (a : Degree b g v) (d : Degree b h w) :
    Degree b (g*h) (V := V ⊗ W) (v ⊗ₜ[ℂ] w) := by
  intro U u
  have e := congrArg (fun f => f.hom.hom.hom ((v ⊗ₜ[ℂ] w) ⊗ₜ[ℂ] u))
    (@BraidedCategory.braiding_tensor_left_hom _ _ _ b V W U)
  simp only [Action.comp_hom, Action.associator_inv_hom, Action.associator_hom_hom] at e
  change cross b (V ⊗ W) U ((v ⊗ₜ[ℂ] w) ⊗ₜ[ℂ] u) =
    (TensorProduct.assoc ℂ U V W) (TensorProduct.map (cross b V U) LinearMap.id
      ((TensorProduct.assoc ℂ V U W).symm (TensorProduct.map LinearMap.id (cross b W U)
        ((TensorProduct.assoc ℂ V W U) ((v ⊗ₜ[ℂ] w) ⊗ₜ[ℂ] u))))) at e
  rw [TensorProduct.assoc_tmul, TensorProduct.map_tmul, d, LinearMap.id_apply,
    TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul, a, LinearMap.id_apply,
    TensorProduct.assoc_tmul] at e
  rw [map_mul]
  exact e

omit [Fintype G] in
theorem Degree.map (a : Degree b g v) (f : V ⟶ W) : Degree b g (V := W) (f.hom.hom.hom v) := by
  intro U u
  have e := congrArg (fun t => t.hom.hom.hom (v ⊗ₜ[ℂ] u))
    (@BraidedCategory.braiding_naturality_left _ _ _ b V W f U)
  change cross b W U (f.hom.hom.hom v ⊗ₜ[ℂ] u) =
    TensorProduct.map LinearMap.id f.hom.hom.hom (cross b V U (v ⊗ₜ[ℂ] u)) at e
  rw [a, TensorProduct.map_tmul, LinearMap.id_apply] at e
  exact e

omit [Fintype G] in
theorem Degree.translate (a : Degree b g v) (x : G) :
    Degree b (x*g*x⁻¹) (V := V) (V.ρ x v) := by
  intro U u
  let z := U.ρ x⁻¹ u
  have e := congrArg (fun t => t.hom.hom (v ⊗ₜ[ℂ] z))
    ((@BraidedCategory.braiding _ _ _ b V U).hom.comm x)
  change cross b V U (V.ρ x v ⊗ₜ[ℂ] U.ρ x z) =
    TensorProduct.map (U.ρ x) (V.ρ x) (cross b V U (v ⊗ₜ[ℂ] z)) at e
  have q : U.ρ x z = u := by
    unfold z
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl
  rw [q, a, TensorProduct.map_tmul] at e
  rw [map_mul,map_mul]
  exact e

theorem Degree.unique (a : Degree b g v) (d : Degree b h v) (nv : v ≠ 0) : g = h := by
  have t := (a (L) (B 1)).symm.trans (d (L) (B 1))
  change leftRegular g (B 1) ⊗ₜ[ℂ] v = leftRegular h (B 1) ⊗ₜ[ℂ] v at t
  rw [leftRegular_basis, leftRegular_basis, mul_one, mul_one] at t
  by_contra ne
  have e := congrArg (atIndex V g) t
  simp [atIndex_tmul, Pi.basisFun_apply, ne, nv] at e

theorem pure_ne_zero {M N : Type} [AddCommGroup M] [AddCommGroup N] [Module ℂ M] [Module ℂ N]
    {m : M} {n : N} (hm : m ≠ 0) (hn : n ≠ 0) : m ⊗ₜ[ℂ] n ≠ 0 := by
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one ℂ hm
  intro e
  apply hn
  simpa [hf] using congrArg (fun t => TensorProduct.lid ℂ N (f.rTensor N t)) e

variable (b)

/-- The degrees occurring on some nonzero vector. -/
def degrees : Submonoid G where
  carrier := {g | ∃ (V : RepG) (v : V), v ≠ 0 ∧ Degree b g v}
  one_mem' := by
    refine ⟨𝟙_ (RepG),(1 : ℂ),(one_ne_zero : (1 : ℂ) ≠ 0),?_⟩
    intro W w
    unfold cross
    rw [@braiding_tensorUnit_left _ _ _ b, map_one]
    change (TensorProduct.rid ℂ W).symm
      (TensorProduct.lid ℂ W ((1 : ℂ) ⊗ₜ[ℂ] w)) = w ⊗ₜ[ℂ] (1 : ℂ)
    simp
  mul_mem' := by
    rintro g h ⟨V,v,n,a⟩ ⟨W,w,m,d⟩
    exact ⟨V ⊗ W,_,pure_ne_zero n m,a.tensor d⟩

def support : Subgroup G where
  toSubmonoid := degrees b
  inv_mem' := by
    intro x hx
    have e : x ^ (orderOf x - 1) = x⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos x),pow_orderOf_eq_one]
    rw [← e]
    exact (degrees b).pow_mem hx _

instance : (support b).Normal where
  conj_mem := by
    rintro g ⟨V,v,n,a⟩ x
    refine ⟨V,_,?_,a.translate x⟩
    intro h
    have e := congrArg (V.ρ x⁻¹) h
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, map_zero] at e
    exact n e

instance : IsMulCommutative (support b) := by
  refine ⟨⟨?_⟩⟩
  rintro ⟨g,V,v,n,a⟩ ⟨h,W,w,m,d⟩
  let c := @BraidedCategory.braiding (RepG) _ _ (inferInstance : SymmetricCategory (RepG)).toBraidedCategory V W
  exact Subtype.ext (((a.tensor d).map c.hom).unique (d.tensor a) (pure_ne_zero m n))

theorem witness (x : support b) : ∃ (V : RepG) (v : V), v ≠ 0 ∧ Degree b x.val v := x.property

end Crossing
end CatLib.FiniteGroupRepresentations
