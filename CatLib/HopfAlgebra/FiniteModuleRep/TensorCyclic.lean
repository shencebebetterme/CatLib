/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:10:15 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.Tensor
public import CatLib.HopfAlgebra.AntipodeComultiplication

/-! # Tensor products with a cyclic Hopf representation

The antipode cancels the unwanted half of a diagonal action. Consequently
a cyclic vector in the first factor, tensored with all vectors of the
second, generates the tensor product. The reversed assertion needs only
surjectivity of the antipode.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep
open CategoryTheory Coalgebra HopfAlgebra TensorProduct
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

variable {k A : Type*} [Field k] [Ring A] [HopfAlgebra k A]

section Algebra
variable {ι : Type*} {a : A} (r : Coalgebra.Repr k a ι)

/-- Move the action in the first tensor factor into the diagonal action. -/
theorem comul_left_cancel :
    ∑ i ∈ r.index, comul (R := k) (r.left i) * (1 ⊗ₜ[k] antipode k (r.right i)) =
      a ⊗ₜ[k] (1 : A) := by
  let l i := ℛ k (r.left i)
  let s i := ℛ k (r.right i)
  let m := LinearMap.mul' k A ∘ₗ (antipode k (A := A)).lTensor A
  have e := congrArg (m.lTensor A) (sum_tmul_tmul_eq r l s)
  simp only [map_sum, LinearMap.lTensor_tmul, m, LinearMap.comp_apply,
    LinearMap.mul'_apply] at e
  have d := congrArg ((Algebra.linearMap k A).lTensor A) (sum_tmul_counit_eq r)
  simp only [map_sum, LinearMap.lTensor_tmul, Algebra.linearMap_apply, map_one] at d
  simp_rw [← tmul_sum, sum_mul_antipode_eq_algebraMap_counit] at e
  refine Eq.trans ?_ (e.trans d)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← (l i).eq, Finset.sum_mul]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one]

/-- The reversed identity works on the image of the antipode. -/
theorem comul_right_cancel :
    ∑ i ∈ r.index, comul (R := k) (antipode k (r.left i)) * (r.right i ⊗ₜ[k] 1) =
      (1 : A) ⊗ₜ[k] antipode k a := by
  let l i := ℛ k (r.left i)
  let s i := ℛ k (r.right i)
  let m := LinearMap.mul' k A ∘ₗ (antipode k (A := A)).rTensor A
  let f := (TensorProduct.comm k A A).toLinearMap ∘ₗ TensorProduct.map (antipode k) m
  have e := congrArg f (sum_tmul_tmul_eq r l s)
  simp only [map_sum, f, TensorProduct.map_tmul, m, LinearMap.comp_apply,
    LinearMap.rTensor_tmul, LinearMap.mul'_apply, LinearEquiv.coe_toLinearMap, comm_tmul] at e
  have d := congrArg ((TensorProduct.comm k A A).toLinearMap ∘ₗ
    TensorProduct.map (antipode k) (Algebra.linearMap k A)) (sum_tmul_counit_eq r)
  simp only [map_sum, LinearMap.comp_apply, TensorProduct.map_tmul, Algebra.linearMap_apply,
    map_one, LinearEquiv.coe_toLinearMap, comm_tmul] at d
  simp_rw [← sum_tmul, sum_antipode_mul_eq_algebraMap_counit] at e
  refine Eq.trans ?_ (e.trans d)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show comul (R := k) (antipode k (r.left i)) = _ from
    LinearMap.congr_fun comul_antipode_reverse (r.left i)]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ← (l i).eq,
    map_sum, Finset.sum_mul, comm_tmul, TensorProduct.map_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one]

end Algebra

variable {X Y Z : FiniteModuleRep k A} {x : X.V} {y : Y.V}

section Generation
variable (U : Submodule k (tensor X Y).V)
  (stable : ∀ a u, u ∈ U → (tensor X Y).ρ a u ∈ U)

private theorem mem_of_tmul (h : ∀ (u : X.V) (v : Y.V), u ⊗ₜ[k] v ∈ U)
    (z : (tensor X Y).V) : z ∈ U := by
  change X.V ⊗[k] Y.V at z
  induction z using TensorProduct.inductionOn with
  | add _ _ ha hb => exact U.add_mem ha hb
  | tmul u v => exact h u v

include stable in
/-- A stable subspace containing `x ⊗ Y` contains the entire tensor product
when `x` is cyclic. -/
theorem tensor_generated_left (hx : ∀ u : X.V, ∃ a : A, X.ρ a x = u)
    (h : ∀ v : Y.V, x ⊗ₜ[k] v ∈ U) (z : (tensor X Y).V) : z ∈ U := by
  refine mem_of_tmul U (fun u v => ?_) z
  obtain ⟨a,rfl⟩ := hx u
  let r := ℛ k a
  have e := congrArg (fun t => X.tensorAction Y t (x ⊗ₜ[k] v)) (comul_left_cancel r)
  simp only [map_sum, LinearMap.sum_apply, tensorAction_tmul, TensorProduct.map_tmul,
    map_one, Module.End.one_apply] at e
  rw [← e]
  apply U.sum_mem
  intro i _
  rw [map_mul, Module.End.mul_apply, tensorAction_tmul, TensorProduct.map_tmul,
    map_one, Module.End.one_apply]
  exact stable _ _ (h _)

include stable in
/-- A cyclic vector in the right factor gives the reversed generation
statement when the antipode is surjective. -/
theorem tensor_generated_right (hs : Function.Surjective (antipode k (A := A)))
    (hy : ∀ v : Y.V, ∃ a : A, Y.ρ a y = v)
    (h : ∀ u : X.V, u ⊗ₜ[k] y ∈ U) (z : (tensor X Y).V) : z ∈ U := by
  refine mem_of_tmul U (fun u v => ?_) z
  obtain ⟨a,rfl⟩ := hy v
  obtain ⟨a,rfl⟩ := hs a
  let r := ℛ k a
  have e := congrArg (fun t => X.tensorAction Y t (u ⊗ₜ[k] y)) (comul_right_cancel r)
  simp only [map_sum, LinearMap.sum_apply, tensorAction_tmul, TensorProduct.map_tmul,
    map_one, Module.End.one_apply] at e
  rw [← e]
  apply U.sum_mem
  intro i _
  rw [map_mul, Module.End.mul_apply, tensorAction_tmul, TensorProduct.map_tmul,
    map_one, Module.End.one_apply]
  exact stable _ _ (h _)

end Generation

private theorem ker_stable (f g : X ⟶ Y) (a : A) (u : X.V)
    (hu : u ∈ LinearMap.ker (f.hom.hom - g.hom.hom)) :
    X.ρ a u ∈ LinearMap.ker (f.hom.hom - g.hom.hom) := by
  rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at hu ⊢
  rw [f.comm, g.comm, hu]

theorem tensor_hom_ext_left (f g : tensor X Y ⟶ Z)
    (hx : ∀ u : X.V, ∃ a : A, X.ρ a x = u)
    (h : ∀ v : Y.V, f.hom.hom (x ⊗ₜ[k] v) = g.hom.hom (x ⊗ₜ[k] v)) : f = g := by
  apply hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  have e := tensor_generated_left _ (ker_stable f g) hx (fun v => by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    exact h v) z
  rwa [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at e

theorem tensor_hom_ext_right (hs : Function.Surjective (antipode k (A := A)))
    (f g : tensor X Y ⟶ Z) (hy : ∀ v : Y.V, ∃ a : A, Y.ρ a y = v)
    (h : ∀ u : X.V, f.hom.hom (u ⊗ₜ[k] y) = g.hom.hom (u ⊗ₜ[k] y)) : f = g := by
  apply hom_ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  have e := tensor_generated_right _ (ker_stable f g) hs hy (fun u => by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
    exact h u) z
  rwa [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at e

end CatLib.FiniteModuleRep
