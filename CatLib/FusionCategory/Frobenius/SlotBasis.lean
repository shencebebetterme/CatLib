/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 04:55:02 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LineBlocks
public import CatLib.FusionCategory.FusionMultiplicity.SlotBasis
public import CatLib.FusionCategory.Frobenius.TreeCoefficient

/-! # The canonical bases of the active multiplicity slots

Identify the columns from a homogeneous line to a product of two
lines with the allowed slots. Compute the action of the tensorator
on these bases, including the case of zero multiplicity.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.Rules
open CategoryTheory FusionChannels VertexGauge
set_option backward.isDefEq.respectTransparency false
variable {I M k : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    [Field k] {N : Rules I M}

theorem slotVertex_tensorator (u : N.VertexGauge k) (a b c : I) (i : M) :
    N.slotVertex k a b c i ≫ tensorator u (GradedVec.line k a) (GradedVec.line k b) =
      ∑ j, (N.vertexAction k a b c u).val i j • N.slotVertex k a b c j := by
  apply (homFromLine c _).injective
  rw [map_sum]
  change component (_ ≫ _) c (lineOne c) = _
  rw [component_comp,slotVertex_generator,tensorator_pure]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul]
  exact congrArg ((N.vertexAction k a b c u).val i j • ·) (N.slotVertex_generator k a b c j).symm

end CatLib.FusionMultiplicity.Rules

namespace CatLib.Frobenius.BraidCoordinates
open CategoryTheory MonoidalCategory FusionChannels FusionMultiplicity FusionMultiplicity.Rules
open Module Matrix VertexGauge
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    (N : Rules I M) (k : Type) [Field k]

abbrev Active (a b c : I) := N.Slot a b c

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

theorem slot_gen (a b c : I) (i : Active N a b c) :
    component (slotBasis N k a b c i) c (lineOne c) = gen N a b c i := by
  rw [slotBasis_apply,slotVertex_generator]
  rfl

theorem slot_repr (a b c : I) (f : GradedVec.line k c ⟶ pair N k a b) (i : Active N a b c) :
    (slotBasis N k a b c).repr f i = coord N a b c i (component f c (lineOne c)) := by
  have h := congrArg (coord N a b c i ∘ homFromLine c _)
    ((slotBasis N k a b c).sum_repr f)
  have e (j : Active N a b c) :
      homFromLine c _ (slotBasis N k a b c j) = gen N a b c j := slot_gen N k a b c j
  simp only [Function.comp_apply,map_sum,map_smul,smul_eq_mul,e,coord_active] at h
  simpa using! h

theorem tensorator_slot (u : N.VertexGauge k) (a b c : I) (i : Active N a b c) :
    slotBasis N k a b c i ≫ tensorator u (GradedVec.line k a) (GradedVec.line k b) =
      ∑ j : Active N a b c, (N.vertexAction k a b c u).val i j • slotBasis N k a b c j := by
  rw [slotBasis_apply,slotVertex_tensorator,← Fintype.sum_subtype_add_sum_subtype
    (fun j => N.allows a b c j)]
  have z : ∑ j : {j // ¬ N.allows a b c j}, (N.vertexAction k a b c u).val i j •
      N.slotVertex k a b c j = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    rw [N.slotVertex_eq_zero k a b c _ j.property,smul_zero]
  rw [z,add_zero]
  simp only [slotBasis_apply]

end CatLib.Frobenius.BraidCoordinates
