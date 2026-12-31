/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 17:13:26 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ExtensionBlocks

/-! # A cyclic vector fixed by a lift of Frobenius

Cyclicity passes to a quotient. When the quotient has no negative
weights, a summand of strictly negative weight would have to contain
a nonzero fixed vector. The same extension construction gives geometric
semisimplicity for successive quotients of weight zero.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Weights
open Module LinearMap
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open Companion.Diagonal

variable {A V L : Type} [Group A] [TopologicalSpace A] [AddCommGroup V] [Module ℂ V]
  [NormedField L] {κ : ℂ →+* L} {P Q : Submodule ℂ V}
  (d : IsCompl P Q) (ρ : Representation ℂ A V) (h : ∀ g, ∀ v ∈ P, ρ g v ∈ P)
local notation "α" => inside d ρ h
local notation "β" => outside d ρ h

variable {B : Type} [Group B] {i : B →* A} {a t : A}

def Cyclic (i : B →* A) (ρ : Representation ℂ A V) (a : A) : Prop :=
  ∃ v, ρ a v = v ∧ ∀ S : Submodule ℂ V, (∀ g, ρ (i g) v ∈ S) → S = ⊤

omit [TopologicalSpace A] in
theorem quotient_cyclic (k : Cyclic i ρ a) : Cyclic i β a := by
  obtain ⟨v,e,f⟩ := k
  refine ⟨Q.projectionOnto P d.symm v,by rw [← proj,e],?_⟩
  intro S hS
  have n := f (S.comap (Q.projectionOnto P d.symm)) (by
    intro g
    rw [Submodule.mem_comap,proj]
    exact hS g)
  apply top_unique
  intro w _
  have m : w.val ∈ S.comap (Q.projectionOnto P d.symm) := by rw [n]; trivial
  rwa [Submodule.mem_comap,Submodule.projectionOnto_apply_left] at m

omit [TopologicalSpace A] in
theorem corrected_span (u : Q →ₗ[ℂ] P) (v : V) :
    ∃ w : P, w.val + corrected u (Q.projectionOnto P d.symm v) = v := by
  let y := Q.projectionOnto P d.symm v
  refine ⟨P.projectionOnto Q d v + u y,?_⟩
  change (P.projectionOnto Q d v).val + (u y).val + (y.val - (u y).val) = v
  rw [add_assoc,add_sub_cancel]
  exact Submodule.projection_add_projection_eq_self d v

variable [TopologicalSpace B] [CompactSpace B] [T2Space A] [IsTopologicalGroup A]
  [FiniteDimensional ℂ V] {N : NormalInclusion i}
  (c : PlaceContinuous κ ρ) (gap : Vanish N κ t)

include c gap in
theorem cyclic_excludes (k : Cyclic i ρ a) (s : Lower β a) (r : Lower β t)
    (p : Below α a) (w : Upper α t) : P = ⊥ := by
  have t₁ : PlaceContinuous κ α := c.map (projectEnd d)
  have t₂ : PlaceContinuous κ β := c.map (projectEnd d.symm)
  obtain ⟨u,eu,fu⟩ := gap.simultaneous (continuous_hom t₂ t₁) (extension d ρ h c)
    (hom_upper r w) (hom_below s p)
  obtain ⟨v,e,f⟩ := k
  let y := Q.projectionOnto P d.symm v
  have hy : β a y = y := by unfold y; rw [← proj,e]
  obtain ⟨x,hx⟩ := corrected_span d u v
  have fix : α a x = x := by
    have l := congrArg (ρ a) hx
    rw [map_add,e,← corrected_commute d ρ h u fu,hy] at l
    exact Subtype.ext ((inc d ρ h a x).trans (add_right_cancel (l.trans hx.symm)))
  have eq : corrected u y = v := by
    rw [p.fixed _ fix,Submodule.coe_zero,zero_add] at hx
    exact hx
  have top := f (LinearMap.range (corrected u)) (fun g => ⟨β (i g) y,
    (corrected_commute d ρ h u (eu g) y).trans (congrArg _ eq)⟩)
  apply bot_unique
  intro x hx
  have m : x ∈ LinearMap.range (corrected u) := by rw [top]; trivial
  obtain ⟨q,rfl⟩ := m
  have t := Submodule.projectionOnto_apply_of_mem_right d.symm hx
  change Q.projectionOnto P d.symm (q.val - (u q).val) = 0 at t
  rw [map_sub,Submodule.projectionOnto_apply_left,
    Submodule.projectionOnto_apply_of_mem_right d.symm (u q).property,sub_zero] at t
  rw [t,map_zero]
  exact zero_mem _

include c gap in
theorem merge (s : Lower β t) (w : Upper α t)
    (x : (pull α i).IsSemisimpleRepresentation) (y : (pull β i).IsSemisimpleRepresentation) :
    (pull ρ i).IsSemisimpleRepresentation := by
  have t₁ : PlaceContinuous κ α := c.map (projectEnd d)
  have t₂ : PlaceContinuous κ β := c.map (projectEnd d.symm)
  obtain ⟨u,eu⟩ := gap.primitive (continuous_hom t₂ t₁) (extension d ρ h c) (hom_upper s w)
  apply semisimple_of_sum (σ := pull ρ i) x y ⟨P.subtype,fun g => LinearMap.ext fun v => inc d ρ h (i g) v⟩
    ⟨corrected u,fun g => LinearMap.ext (corrected_commute d ρ h u (eu g))⟩
  intro v
  obtain ⟨z,eq⟩ := corrected_span d u v
  exact ⟨z,_,eq⟩

end CatLib.Frobenius.External.Companion.Weights
