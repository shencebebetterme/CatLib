/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 00:56:43 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.NumberFieldFans

/-! # Combining the pentagon equations with all primitive variables -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.AlgebraicPoints
open Module Function Filter Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 740000


theorem augmented_iff {I J U W E : Type} [AddCommGroup U] [Module ℂ U]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup E] [Module ℂ E]
    (c : I → W) (b : Basis J ℂ U) (f : W →ₗ[ℂ] E) (g : U →ₗ[ℂ] E)
    {p : Submodule ℂ W} (e : ∀ w, w ∈ p ↔ f w ∈ g.range) (y : W) :
    y ∈ Submodule.span ℂ (Set.range c) ⊔ p ↔ f y ∈ Submodule.span ℂ
      (Set.range (Sum.elim (fun i => f (c i)) (fun j => g (b j)))) := by
  rw [Set.Sum.elim_range,Submodule.span_union,
    show Set.range (fun j => g (b j)) = g '' Set.range b from Set.range_comp g b,
    show Set.range (fun i => f (c i)) = f '' Set.range c from Set.range_comp f c,
    ← Submodule.map_span,← Submodule.map_span,b.span_eq,Submodule.map_top]
  constructor
  · intro h
    obtain ⟨a,ha,d,hd,rfl⟩ := Submodule.mem_sup.mp h
    rw [map_add]
    exact Submodule.add_mem_sup ⟨a,ha,rfl⟩ ((e d).mp hd)
  intro h
  obtain ⟨_,⟨a,ha,rfl⟩,d,hd,eq⟩ := Submodule.mem_sup.mp h
  refine Submodule.mem_sup.mpr ⟨a,ha,y-a,(e _).mpr ?_,by abel⟩
  rwa [map_sub,← eq,add_sub_cancel_left]

open Sphere Hodge Hodge.Weighted External groupCohomology
variable {r : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

namespace Problem
open Sample

/-- The normalization is tested on every four-point word. -/
inductive Row (r : ℕ) where
  | start
  | normalize (g : Ordered r 4)
  | turn
  | left (e : Side)
  | right (e : Side)
  | period (e : Side)

variable (d : Sample r V)

def equation (w : Rows V) : Row r → V
  | .start => diff d.σ w.1 (Four.zero r) - level w • (d.c (Four.zero r) : V)
  | .normalize g => diff d.σ w.2.1 g - level w • diff d.σ d.z g
  | .turn => w.2.2.1 - w.2.1
  | .left e => level w • (d.b (x r e) : V)
  | .right e => level w • (d.b (y r e) : V)
  | .period e => w.2.2.2.1 e

def primitive (u : Flag → V) : Row r → V
  | .start | .normalize _ | .turn => 0
  | .left e => diff d.ρ (u (first e)) (x r e)
  | .right e => diff d.ρ (u (last e)) (y r e)
  | .period e => u (first e) - u (last e)

def lhs : Rows V →ₗ[ℂ] (Row r → V) where
  toFun := equation d
  map_add' a b := by
    funext e
    cases e <;> simp [equation,diff,level,add_smul] <;> abel
  map_smul' t a := by
    funext e
    cases e <;> simp [equation,diff,level,mul_smul,smul_sub]

def nodes : (Flag → V) →ₗ[ℂ] (Row r → V) where
  toFun := primitive d
  map_add' a b := by
    funext e
    cases e <;> simp [primitive,diff] <;> abel
  map_smul' t a := by
    funext e
    cases e <;> simp [primitive,diff,smul_sub]

def components : (Row r → V) →ₗ[ℂ] (Idx V × Row r → ℂ) :=
  LinearMap.pi fun p => (coord p.1).comp (LinearMap.proj p.2)

def L := components.comp (lhs d)
def N := components.comp (nodes d)

theorem residual (w : Rows V) : w ∈ d.residual ↔ L d w ∈ (N d).range := by
  rw [d.residual_iff,LinearMap.mem_range]
  constructor
  · rintro ⟨a,b,c,u,k⟩
    refine ⟨u,?_⟩
    funext p
    apply congrArg (coord p.1)
    change primitive d u p.2 = equation d w p.2
    cases p.2 with
    | start => exact (sub_eq_zero.mpr a).symm
    | normalize g => exact (sub_eq_zero.mpr (b g)).symm
    | turn => exact (sub_eq_zero.mpr c).symm
    | left e => exact (k e).1
    | right e => exact (k e).2.1
    | period e => exact (k e).2.2
  rintro ⟨u,h⟩
  have z (p : Row r) : equation d w p = primitive d u p :=
    AlgebraicPoints.ext fun i => congrFun h.symm (i,p)
  exact ⟨sub_eq_zero.mp (z .start),fun g => sub_eq_zero.mp (z (.normalize g)),
    sub_eq_zero.mp (z .turn),u,fun e =>
      ⟨(z (.left e)).symm,(z (.right e)).symm,(z (.period e)).symm⟩⟩

abbrev Vertex (V : Type) [AddCommGroup V] [Module ℂ V] := Σ _ : Flag, Idx V

def directions (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] :
    Basis (Vertex V) ℂ (Flag → V) := Pi.basis (fun _ => base V)

def columns : Ordered r 4 ⊕ Vertex V → Idx V × Row r → ℂ :=
  Sum.elim (fun g => L d (d.column g)) (fun j => N d (directions V j))

theorem in_span : d.InSpan ↔ L d (rhs V) ∈ Submodule.span ℂ (Set.range (columns d)) :=
  augmented_iff d.column (directions V) (L d) (N d) (residual d) (rhs V)

def space : Submodule ℂ (Idx V × Row r → ℂ) := (L d).range ⊔ (N d).range

instance : FiniteDimensional ℂ (space d) := by unfold space; infer_instance

theorem mem_space (j) : columns d j ∈ space d := by
  cases j with
  | inl g => exact Submodule.mem_sup_left (show L d (d.column g) ∈ (L d).range from ⟨_,rfl⟩)
  | inr j => exact Submodule.mem_sup_right (show N d (directions V j) ∈ (N d).range from ⟨_,rfl⟩)

end Problem

end CatLib.Frobenius.AlgebraicPoints
