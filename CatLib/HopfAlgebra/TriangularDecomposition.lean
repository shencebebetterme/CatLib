/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 03:54:44 +08:00
-/
module

public import CatLib.HopfAlgebra.GroupLikeTensor
public import CatLib.HopfAlgebra.TaftWilson
public import Mathlib.RingTheory.HopfAlgebra.Convolution

/-! # Triangular decomposition by convolution

The projections retaining the two halves and their shared torus recover
the identity. On skew primitives this becomes inclusion-exclusion.
-/

@[expose] public section
noncomputable section
namespace CatLib.TriangularDecomposition
open Coalgebra HopfAlgebra WithConv GroupLikeTensor
open scoped TensorProduct RingTheory.LinearMap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {k P N H : Type*} [Field k] [AddCommGroup P] [Module k P] [Coalgebra k P]
    [AddCommGroup N] [Module k N] [Coalgebra k N] [Ring H] [HopfAlgebra k H]

def product (a : P →ₗc[k] H) (b : N →ₗc[k] H) : P ⊗[k] N →ₗc[k] H :=
  (Bialgebra.mulCoalgHom k H).comp (Coalgebra.TensorProduct.map a b)

@[simp] theorem product_tmul (a : P →ₗc[k] H) (b : N →ₗc[k] H) (x : P) (y : N) :
    product a b (x ⊗ₜ[k] y) = a x * b y := rfl

def cv {C : Type*} [AddCommGroup C] [Module k C] [Coalgebra k C] (f : C →ₗc[k] H) :
    WithConv (C →ₗ[k] H) := toConv f.toLinearMap

def anti {C : Type*} [AddCommGroup C] [Module k C] [Coalgebra k C] (f : C →ₗc[k] H) :
    WithConv (C →ₗ[k] H) := toConv (antipode k ∘ₗ f.toLinearMap)

theorem anti_left {C : Type*} [AddCommGroup C] [Module k C] [Coalgebra k C]
    (f : C →ₗc[k] H) : anti f * cv f = 1 := by
  have e := congrArg (f.convPrecomp (A := H)) (LinearMap.antipode_mul_id (R := k) (C := H))
  rw [map_mul,map_one] at e
  exact e

theorem anti_right {C : Type*} [AddCommGroup C] [Module k C] [Coalgebra k C]
    (f : C →ₗc[k] H) : cv f * anti f = 1 := by
  have e := congrArg (f.convPrecomp (A := H)) (LinearMap.id_mul_antipode (R := k) (C := H))
  rw [map_mul,map_one] at e
  exact e

theorem cv_product (a : P →ₗc[k] H) (b : N →ₗc[k] H) :
    cv (product a b) = cv (a.comp first) * cv (b.comp second) := by
  apply WithConv.ext
  refine LinearMap.ext fun x => ?_
  change LinearMap.mul' k H (TensorProduct.map a.toLinearMap b.toLinearMap x) =
    LinearMap.mul' k H (TensorProduct.map (a.toLinearMap ∘ₗ first.toLinearMap)
      (b.toLinearMap ∘ₗ second.toLinearMap) (comul x))
  rw [TensorProduct.map_comp,LinearMap.comp_apply,project_comul]

theorem anti_product (a : P →ₗc[k] H) (b : N →ₗc[k] H) :
    anti (product a b) = anti (b.comp second) * anti (a.comp first) := by
  refine left_inv_eq_right_inv (anti_left _) ?_
  rw [cv_product,mul_assoc,← mul_assoc (cv _) (anti _),anti_right,one_mul,anti_right]

private theorem ext_tmul {f g : P ⊗[k] N →ₗc[k] H}
    (e : ∀ x y, f (x ⊗ₜ[k] y) = g (x ⊗ₜ[k] y)) : f = g := by
  have h : f.toLinearMap = g.toLinearMap := TensorProduct.ext' e
  exact CoalgHom.ext fun z => LinearMap.congr_fun h z

variable (a : P →ₗc[k] H) (b : N →ₗc[k] H) (p r n : H →ₗc[k] H)

theorem reconstruction (hs : Function.Surjective (product a b))
    (hp : ∀ x y, p (a x * b y) = a x * r (b y))
    (hr : ∀ x y, r (a x * b y) = r (a x) * r (b y))
    (hn : ∀ x y, n (a x * b y) = r (a x) * b y) :
    cv p * anti r * cv n = toConv LinearMap.id := by
  have ep : p.comp (product a b) = product a (r.comp b) := ext_tmul hp
  have er : r.comp (product a b) = product (r.comp a) (r.comp b) := ext_tmul hr
  have en : n.comp (product a b) = product (r.comp a) b := ext_tmul hn
  apply CoalgHom.convPrecomp_injective hs
  rw [map_mul,map_mul]
  change cv (p.comp (product a b)) * anti (r.comp (product a b)) * cv (n.comp (product a b)) =
    cv (product a b)
  rw [ep,er,en,cv_product,anti_product,cv_product,cv_product]
  rw [mul_assoc (cv _) (cv _) (anti _ * anti _),← mul_assoc (cv _) (anti _) (anti _),
    anti_right,one_mul,mul_assoc,← mul_assoc (anti _),anti_left,one_mul]

theorem first_order (pt : IsPointedCoalgebra k H)
    (e : cv p * anti r * cv n = toConv LinearMap.id)
    (hp : ∀ g : GroupLike k H, p g.val = r g.val)
    (hn : ∀ g : GroupLike k H, n g.val = r g.val)
    {x : H} (hx : x ∈ coalgebraCoradicalFiltration k H 1) :
    x = p x - r x + n x := by
  let f := (cv p - cv r) * anti r
  let t := cv n - cv r
  have a (g : GroupLike k H) : f.ofConv g.val = 0 := by
    unfold f
    rw [LinearMap.convMul_apply,g.isGroupLikeElem_val.comul_eq_tmul_self,
      TensorProduct.map_tmul,LinearMap.mul'_apply,ofConv_sub,LinearMap.sub_apply]
    change (p g.val - r g.val) * _ = 0
    rw [hp,sub_self,zero_mul]
  have b (g : GroupLike k H) : t.ofConv g.val = 0 := sub_eq_zero.mpr (hn g)
  have z : (f*t).ofConv x = 0 := by
    rw [TaftWilson.coradical_one_eq_span pt] at hx
    induction hx using Submodule.span_induction with
    | mem x h =>
      rcases h with ⟨g,rfl⟩|⟨g,h,w⟩
      · rw [LinearMap.convMul_apply,g.isGroupLikeElem_val.comul_eq_tmul_self,
          TensorProduct.map_tmul,LinearMap.mul'_apply,a,zero_mul]
      · rw [LinearMap.convMul_apply,w.comul_eq_tmul_add_tmul,map_add,
          TensorProduct.map_tmul,TensorProduct.map_tmul,a,b,TensorProduct.zero_tmul,
          TensorProduct.tmul_zero,add_zero,map_zero]
    | zero => exact map_zero _
    | add _ _ _ _ ha hb => rw [map_add,ha,hb,add_zero]
    | smul _ _ _ h => rw [map_smul,h,smul_zero]
  unfold f t at z
  rw [sub_mul,anti_right,sub_mul,one_mul,mul_sub,e,mul_assoc,anti_left,mul_one,
    ofConv_sub,ofConv_sub,ofConv_sub,LinearMap.sub_apply,LinearMap.sub_apply,LinearMap.sub_apply] at z
  change x - p x - (n x - r x) = 0 at z
  rw [sub_eq_zero,sub_eq_iff_eq_add] at z
  exact z.trans (by abel)

end CatLib.TriangularDecomposition
