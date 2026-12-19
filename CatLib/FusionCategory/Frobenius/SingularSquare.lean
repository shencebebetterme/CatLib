/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 10:58:47 +08:00
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Convex.Contractible

/-! # Singular squares in the degree-one comparison

The four edges are read bottom, right, left, top. These witnesses use
actual continuous maps, so an edge assignment satisfying the square
identity will descend to the fundamental groupoid.
-/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.PathGeometry
open CategoryTheory
open scoped Classical unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {x y z w : X}

def Fills (p : Path x y) (q : Path y z) (u : Path x w) (v : Path w z) : Prop :=
  ∃ F : C(I × I, X), (∀ t, F (t,0) = p t) ∧ (∀ t, F (1,t) = q t) ∧
    (∀ t, F (0,t) = u t) ∧ (∀ t, F (t,1) = v t)

theorem Fills.map {p : Path x y} {q : Path y z} {u : Path x w} {v : Path w z}
    (h : Fills p q u v) (f : C(X,Y)) :
    Fills (p.map f.continuous) (q.map f.continuous) (u.map f.continuous) (v.map f.continuous) := by
  obtain ⟨F,a,b,c,d⟩ := h
  exact ⟨f.comp F,fun t => congrArg f (a t),fun t => congrArg f (b t),
    fun t => congrArg f (c t),fun t => congrArg f (d t)⟩

theorem fills_trans (p : Path x y) (q : Path y z) :
    Fills p q (Path.refl x) (p.trans q) := by
  refine ⟨⟨fun t => (p.trans q).extend (t.1.val * (1+t.2.val) / 2), by fun_prop⟩,?_,?_,?_,?_⟩
  · intro t
    simp only [ContinuousMap.coe_mk,show (0:I).val = (0:ℝ) by rfl,add_zero,mul_one]
    rw [Path.extend_trans_of_le_half _ _ (by linarith [t.property.2]),
      show 2 * (t.val / 2) = t.val by ring,Path.extend_extends']
  · intro t
    simp only [ContinuousMap.coe_mk,show (1:I).val = (1:ℝ) by rfl,one_mul]
    rw [Path.extend_trans_of_half_le _ _ (by linarith [t.property.1]),
      show 2 * ((1+t.val)/2)-1 = t.val by ring,Path.extend_extends']
  · intro t
    simp
  intro t
  simp only [ContinuousMap.coe_mk,show (1:I).val = (1:ℝ) by rfl]
  rw [show t.val * (1+1)/2 = t.val by ring,Path.extend_extends']

theorem fills_homotopic {p q : Path x y} (h : p.Homotopic q) :
    Fills p (Path.refl y) (Path.refl x) q := by
  obtain ⟨F⟩ := h
  exact ⟨⟨fun t => F (t.2,t.1),by fun_prop⟩,F.apply_zero,F.target,F.source,F.apply_one⟩

theorem Fills.homotopic {p : Path x y} {q : Path y z} {u : Path x w} {v : Path w z}
    (h : Fills p q u v) : (p.trans q).Homotopic (u.trans v) := by
  obtain ⟨F,a,b,c,d⟩ := h
  let P : Path ((0,0) : I × I) (1,0) := ⟨⟨fun t => (t,0), by fun_prop⟩,rfl,rfl⟩
  let Q : Path ((1,0) : I × I) (1,1) := ⟨⟨fun t => (1,t), by fun_prop⟩,rfl,rfl⟩
  let U : Path ((0,0) : I × I) (0,1) := ⟨⟨fun t => (0,t), by fun_prop⟩,rfl,rfl⟩
  let V : Path ((0,1) : I × I) (1,1) := ⟨⟨fun t => (t,1), by fun_prop⟩,rfl,rfl⟩
  let : ContractibleSpace I := (convex_Icc (𝕜 := ℝ) (0:ℝ) 1).contractibleSpace ⟨0,unitInterval.zero_mem⟩
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic (P.trans Q) (U.trans V)
  have base : x = F (0,0) := by rw [a,Path.source]
  have last : z = F (1,1) := by rw [b,Path.target]
  refine ⟨((H.map F).pathCast base last).cast ?_ ?_⟩
  · ext t
    change F ((P.trans Q) t) = (p.trans q) t
    rw [Path.trans_apply,Path.trans_apply]
    split
    · exact a _
    exact b _
  ext t
  change F ((U.trans V) t) = (u.trans v) t
  rw [Path.trans_apply,Path.trans_apply]
  split
  · exact c _
  exact d _

end CatLib.Frobenius.PathGeometry
