/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 04:55:02 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LineBlocks
public import CatLib.FusionCategory.Frobenius.TreeCoefficient

/-! # The canonical bases of the active multiplicity slots

Identify the columns from a homogeneous line to a product of two
lines with the allowed slots. Compute the action of the tensorator
on these bases, including the case of zero multiplicity.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoordinates
open CategoryTheory MonoidalCategory FusionChannels FusionMultiplicity FusionMultiplicity.Rules
open Module Matrix VertexGauge
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    (N : Rules I M) (k : Type) [Field k]

abbrev Active (a b c : I) := {i : M // N.allows a b c i}

theorem coord_active (a b c : I) (i j : Active N a b c) :
    coord N a b c j (gen N a b c i) = if i = j then (1 : k) else 0 := by
  rw [coord_gen,mask,diagonal_apply]
  simp [i.property,Subtype.ext_iff]

theorem expand (a b c : I) (x : Fiber (pair N k a b) c) :
    ∑ i : Active N a b c, coord N a b c i x • gen N a b c i = x := by
  have h : ∑ i : Active N a b c,
      (coord (k := k) N a b c i).smulRight (gen N a b c i) = LinearMap.id := by
    apply gen_ext
    intro j
    by_cases hj : N.allows a b c j
    · let t : Active N a b c := ⟨j,hj⟩
      simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.id_apply]
      change ∑ i : Active N a b c, coord N a b c i (gen N a b c t) • gen N a b c i =
        gen (k := k) N a b c t
      simp [coord_active,ite_smul]
    · simp [gen,Rules.pure,hj]
  simpa only [LinearMap.sum_apply, LinearMap.smulRight_apply,LinearMap.id_apply]
    using DFunLike.congr_fun h x

def fiberEquiv (a b c : I) :
    Fiber (pair N k a b) c ≃ₗ[k] (Active N a b c → k) where
  toFun x i := coord N a b c i x
  invFun f := ∑ i, f i • gen N a b c i
  left_inv := expand N k a b c
  right_inv f := by
    funext j
    simp only [map_sum,map_smul,coord_active,smul_eq_mul]
    simp
  map_add' x y := funext fun i => map_add (coord N a b c i) x y
  map_smul' t x := funext fun i => map_smul (coord N a b c i) t x

def slotBasis (a b c : I) :
    Basis (Active N a b c) k (GradedVec.line k c ⟶ pair N k a b) :=
  Basis.ofEquivFun ((homFromLine c _).trans (fiberEquiv N k a b c))

theorem slot_repr (a b c : I) (f : GradedVec.line k c ⟶ pair N k a b) (i : Active N a b c) :
    (slotBasis N k a b c).repr f i =
      coord N a b c i (component f c (lineOne c)) := Basis.ofEquivFun_repr_apply _ _ _

theorem slot_gen (a b c : I) (i : Active N a b c) :
    component (slotBasis N k a b c i) c (lineOne c) = gen N a b c i := by
  apply (fiberEquiv N k a b c).injective
  funext j
  change coord N a b c j _ = _
  rw [← slot_repr,Basis.repr_self_apply]
  exact (coord_active N k a b c i j).symm

theorem tensorator_slot (u : N.VertexGauge k) (a b c : I) (i : Active N a b c) :
    slotBasis N k a b c i ≫ tensorator u (GradedVec.line k a) (GradedVec.line k b) =
      ∑ j : Active N a b c, (N.vertexAction k a b c u).val i j • slotBasis N k a b c j := by
  apply (homFromLine c _).injective
  rw [map_sum]
  change component (slotBasis N k a b c i ≫ tensorator u (GradedVec.line k a) (GradedVec.line k b)) c (lineOne c) = _
  rw [component_comp,slot_gen,tensorator_gen,
    ← Fintype.sum_subtype_add_sum_subtype (fun j => N.allows a b c j)]
  rw [show ∑ j : {j // ¬ N.allows a b c j},
      (N.vertexAction k a b c u).val i j • gen N a b c j = 0 by
        apply Finset.sum_eq_zero
        intro j _
        simp [gen,Rules.pure,j.property],add_zero]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul]
  exact congrArg ((N.vertexAction k a b c u).val i j • ·) (slot_gen N k a b c j).symm

end CatLib.Frobenius.BraidCoordinates
