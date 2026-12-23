/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 04:14:07 +08:00
-/
module

public import CatLib.HopfAlgebra.SkewGeneration
public import CatLib.HopfAlgebra.GroupLikeTensor

/-! # Tensor products and coalgebra quotients of skew-generated bialgebras -/

@[expose] public section
noncomputable section
namespace CatLib.SkewGeneration
open Coalgebra WithConv GroupLikeTensor
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type*} [Field k]

variable {A B : Type*} [Ring A] [Bialgebra k A] [Ring B] [Bialgebra k B]

theorem map_generated (j : A →ₐc[k] B) {G : Submonoid (GroupLike k A)}
    (gen : generated G = ⊤) (x : A) : j x ∈ generated (⊤ : Submonoid (GroupLike k B)) := by
  obtain ⟨n,h⟩ := exhaustive gen x
  change Degree G n x at h
  induction h with
  | torus g hg => exact ⟨0,Degree.torus ⟨_,g.isGroupLikeElem_val.map j⟩ trivial⟩
  | skew g h _ _ e =>
    exact ⟨1,Degree.skew (G := ⊤) ⟨_,g.isGroupLikeElem_val.map j⟩ ⟨_,h.isGroupLikeElem_val.map j⟩
      trivial trivial (e.map j)⟩
  | zero => rw [map_zero]; exact Subalgebra.zero_mem _
  | add _ _ i l => rw [map_add]; exact Subalgebra.add_mem _ i l
  | smul _ _ i => rw [map_smul]; exact Subalgebra.smul_mem _ i _
  | mul _ _ i l => rw [map_mul]; exact Subalgebra.mul_mem _ i l
  | mono _ _ i => exact i

def left : A →ₐc[k] A ⊗[k] B where
  toLinearMap := (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] B).toLinearMap
  map_one' := map_one (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] B)
  map_mul' := map_mul (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] B)
  counit_comp := by
    refine LinearMap.ext fun x => ?_
    change counit (R := k) (x ⊗ₜ[k] (1 : B)) = _
    rw [TensorProduct.counit_tmul,Bialgebra.counit_one]; simp
  map_comp_comul := by
    refine LinearMap.ext fun x => ?_
    change TensorProduct.map _ _ (comul x) = comul (x ⊗ₜ[k] (1 : B))
    rw [TensorProduct.comul_tmul,Bialgebra.comul_one]
    generalize comul (R := k) x = z
    induction z using TensorProduct.inductionOn with
    | add _ _ i j => rw [map_add,TensorProduct.add_tmul,map_add,i,j]
    | tmul _ _ => rfl

def right : B →ₐc[k] A ⊗[k] B where
  toLinearMap := (Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B).toLinearMap
  map_one' := map_one (Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B)
  map_mul' := map_mul (Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B)
  counit_comp := by
    refine LinearMap.ext fun x => ?_
    change counit (R := k) ((1 : A) ⊗ₜ[k] x) = _
    rw [TensorProduct.counit_tmul,Bialgebra.counit_one]; simp
  map_comp_comul := by
    refine LinearMap.ext fun x => ?_
    change TensorProduct.map _ _ (comul x) = comul ((1 : A) ⊗ₜ[k] x)
    rw [TensorProduct.comul_tmul,Bialgebra.comul_one]
    generalize comul (R := k) x = z
    induction z using TensorProduct.inductionOn with
    | add _ _ i j => rw [map_add,TensorProduct.tmul_add,map_add,i,j]
    | tmul _ _ => rfl

theorem tensor {G : Submonoid (GroupLike k A)} {F : Submonoid (GroupLike k B)}
    (p : generated G = ⊤) (n : generated F = ⊤) :
    generated (⊤ : Submonoid (GroupLike k (A ⊗[k] B))) = ⊤ := by
  apply top_unique
  intro x h
  clear h
  induction x using TensorProduct.inductionOn with
  | add _ _ i j => exact Subalgebra.add_mem _ i j
  | tmul x y =>
    have e : x ⊗ₜ[k] y = left x * right y := by
      change _ = (x ⊗ₜ[k] (1 : B)) * ((1 : A) ⊗ₜ[k] y)
      rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
    rw [e]
    exact Subalgebra.mul_mem _ (map_generated left p x) (map_generated (right (A := A)) n y)

section
variable {V : Type*} [AddCommGroup V] [Module k V] [Coalgebra k V]
    [FiniteDimensional k A] (q : A →ₗc[k] V) (hq : Function.Surjective q)
    {G : Submonoid (GroupLike k A)} (gen : generated G = ⊤)

include hq gen in
theorem radical {f : WithConv (V →ₗ[k] k)}
    (h : ∀ g ∈ G, f.ofConv (q g.val) = 0) : f ∈ Ring.jacobson (WithConv (V →ₗ[k] k)) := by
  let r := q.convPrecomp (A := k)
  have j := vanishes gen (a := r f) h
  let : FiniteDimensional k (WithConv (A →ₗ[k] k)) :=
    Module.Finite.equiv (WithConv.linearEquiv k (Module.Dual k A)).symm
  let : IsArtinianRing (WithConv (A →ₗ[k] k)) := IsArtinianRing.of_finite k _
  obtain ⟨n,hn⟩ := (IsSemiprimaryRing.isNilpotent :
    IsNilpotent (Ring.jacobson (WithConv (A →ₗ[k] k))))
  rw [← Ideal.jacobson_bot,Ideal.mem_jacobson_iff]
  intro y
  have nil : IsNilpotent (-(y * f)) := by
    refine ⟨n,CoalgHom.convPrecomp_injective (A := k) hq ?_⟩
    rw [map_pow,map_neg,map_mul,map_zero]
    have a := Ideal.pow_mem_pow (neg_mem (Ideal.mul_mem_left _ (r y) j)) n
    rw [hn,Ideal.zero_eq_bot,Submodule.mem_bot] at a
    exact a
  obtain ⟨z,hz⟩ := nil.isUnit_one_sub.exists_left_inv
  rw [sub_neg_eq_add,mul_add,mul_one,← mul_assoc,add_comm] at hz
  exact ⟨z,by rw [hz,sub_self]; exact zero_mem _⟩

include hq gen in
theorem quotient_pointed [IsAlgClosed k] : IsPointedCoalgebra k V := by
  apply isPointedCoalgebra_of_commutative_mod_jacobson
  intro a b
  apply radical q hq gen
  intro g _
  rw [ofConv_sub,LinearMap.sub_apply,LinearMap.convMul_apply,LinearMap.convMul_apply,
    (g.isGroupLikeElem_val.map q).comul_eq_tmul_self,TensorProduct.map_tmul,TensorProduct.map_tmul,
    LinearMap.mul'_apply,LinearMap.mul'_apply,mul_comm,sub_self]

include hq gen in
theorem quotient_groupLike (g : GroupLike k V) : ∃ a ∈ G, q a.val = g.val := by
  classical
  by_contra! h
  have j := radical q hq gen (f := groupLikeDelta g) fun a ha => by
    let b : GroupLike k V := ⟨_,a.isGroupLikeElem_val.map q⟩
    change (groupLikeDelta g).ofConv b.val = 0
    rw [groupLikeDelta_apply,ite_eq_right (show b ≠ g from fun e => h a ha (congrArg GroupLike.val e))]
  have t := eval_groupLike_of_mem_jacobson g j
  simp at t

end
end CatLib.SkewGeneration
