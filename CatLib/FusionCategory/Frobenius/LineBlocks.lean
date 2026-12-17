/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 04:22:03 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BraidAction

/-! # Coordinates of maps on products of homogeneous lines

The slot generators span the graded fiber. The coordinate rows are
dual on active slots and vanish elsewhere. The vertex projector
commutes with every normalized gauge, so the formulas hold without
case distinctions on admissibility of the input and output slots.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoordinates
open CategoryTheory FusionChannels FusionMultiplicity FusionMultiplicity.Rules Matrix Slots
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    (N : Rules I M) {k R : Type} [Field k] [CommRing R]

abbrev pair (k : Type) [Field k] (a b : I) :=
  N.tensor (GradedVec.line k a) (GradedVec.line k b)

def gen (a b c : I) (i : M) : Fiber (pair N k a b) c :=
  N.pure _ _ a b c i (lineOne a) (lineOne b)

def coord (a b c : I) (j : M) : Fiber (pair N k a b) c →ₗ[k] k :=
  N.desc _ _ c fun d e i =>
    if hd : a = d then if he : b = e then
      (LinearMap.proj ⟨hd⟩).smulRight ((LinearMap.proj ⟨he⟩).smulRight
        (if i = j then (1 : k) else 0))
    else 0 else 0

theorem coord_gen (a b c : I) (i j : M) :
    coord N a b c j (gen N a b c i) = N.mask k a b c i j := by
  simp only [coord,gen,N.desc_pure,mask,diagonal_apply]
  change (if N.allows a b c i then (1 : k) • (1 : k) • (if i = j then (1 : k) else 0) else 0) = _
  split_ifs <;> simp

theorem gen_ext (a b c : I) {E : Type*} [AddCommGroup E] [Module k E]
    {f g : Fiber (pair N k a b) c →ₗ[k] E}
    (h : ∀ i, f (gen N a b c i) = g (gen N a b c i)) : f = g := by
  apply N.tensor_ext
  intro d e i _ x y
  by_cases hd : a = d
  · subst d
    by_cases he : b = e
    · subst e
      have hx : ∃ t : k, x = t • lineOne a := by
        refine ⟨x ⟨rfl⟩, ?_⟩
        funext j
        exact (mul_one _).symm
      have hy : ∃ t : k, y = t • lineOne b := by
        refine ⟨y ⟨rfl⟩, ?_⟩
        funext j
        exact (mul_one _).symm
      obtain ⟨s,rfl⟩ := hx
      obtain ⟨t,rfl⟩ := hy
      simp only [map_smul,LinearMap.smul_apply]
      rw [show f (N.pure _ _ a b c i (lineOne a) (lineOne b)) = _ from h i]
      rfl
    · have hy : y = 0 := @Subsingleton.elim _ (GradedVec.line_off k he) _ _
      simp [hy]
  · have hx : x = 0 := @Subsingleton.elim _ (GradedVec.line_off k hd) _ _
    simp [hx]

theorem tensorator_gen (u : N.VertexGauge k) (a b c : I) (i : M) :
    component (VertexGauge.tensorator u (GradedVec.line k a) (GradedVec.line k b)) c
      (gen N a b c i) = ∑ j, (N.vertexAction k a b c u).val i j • gen N a b c j :=
  VertexGauge.tensorator_pure u _ _ a b c i _ _

theorem coord_tensorator (u : N.VertexGauge k) (a b c : I) (j : M)
    (x : Fiber (pair N k a b) c) :
    coord N a b c j (component (VertexGauge.tensorator u
        (GradedVec.line k a) (GradedVec.line k b)) c x) =
      ∑ i, coord N a b c i x * (N.vertexAction k a b c u).val i j := by
  have h : (coord N a b c j).comp (component (VertexGauge.tensorator u
        (GradedVec.line k a) (GradedVec.line k b)) c) =
      ∑ i, (N.vertexAction k a b c u).val i j • coord N a b c i := by
    apply gen_ext
    intro i
    simp only [LinearMap.comp_apply,tensorator_gen,map_sum,map_smul,coord_gen,
      LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
    simpa only [Matrix.mul_apply,mul_comm] using
      congrArg (fun A : Matrix M M k => A i j) (vertex_comm u a b c).eq
  simpa only [LinearMap.comp_apply,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,mul_comm]
    using DFunLike.congr_fun h x

end CatLib.Frobenius.BraidCoordinates
