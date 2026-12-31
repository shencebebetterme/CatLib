/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 20:28:17 +08:00
-/
module

public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Algebra.Polynomial.Roots

/-! # Small fibres of a polynomial away from a closed set. -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Pencil
open Filter Function Set Topology
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 680000

variable {n : ℕ}


open Polynomial Metric

/-- A connected part of the inverse image of a sufficiently small disk
fits inside a single ball avoiding the prescribed punctures. -/
theorem small {S : Set ℂ} (s : IsClosed S) (h : ℂ[X]) (d : h ≠ 0)
    (q : ∀ z ∈ S, h.eval z ≠ 0) :
    ∃ ε > (0 : ℝ), ∀ U : Set ℂ, U.Nonempty → IsPreconnected U →
      (∀ z ∈ U, ‖h.eval z‖ < ε) →
      ∃ z r, U ⊆ ball z r ∧ ball z r ⊆ Sᶜ := by
  let I := {z : ℂ // h.IsRoot z}
  have : Finite I := (finite_setOfPred_isRoot d).to_subtype
  choose r hr hb using fun a : I => isOpen_iff.mp s.isOpen_compl a.val
    (show a.val ∈ Sᶜ from fun ha => q a.val ha a.property)
  let O (a : I) := ball a.val (r a) ∩
    ⋂ b : I, ⋂ _ : a ≠ b, {x : ℂ | dist x a.val < dist x b.val}
  have op (a : I) : IsOpen (O a) :=
    isOpen_ball.inter (isOpen_iInter_of_finite fun _ => isOpen_iInter_of_finite fun _ =>
      isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const))
  have mem (a : I) : a.val ∈ O a :=
    ⟨mem_ball_self (hr a), mem_iInter.mpr fun b => mem_iInter.mpr fun ne => by
      have hn : a.val ≠ b.val := fun e => ne (Subtype.ext e)
      simpa using (dist_pos.mpr hn)⟩
  have dis (a b : I) (ne : a ≠ b) : Disjoint (O a) (O b) := by
    refine Set.disjoint_left.mpr fun z ha hz => ?_
    exact (show dist z a.val < dist z b.val from mem_iInter₂.mp ha.2 b ne).not_ge
      (le_of_lt (show dist z b.val < dist z a.val from mem_iInter₂.mp hz.2 a ne.symm))
  let D := (fun z => h.eval z) '' (⋃ a, O a)ᶜ
  have cl : IsClosed D := h.isClosedMap_eval _ (isOpen_iUnion op).isClosed_compl
  have ne : 0 ∈ Dᶜ := by
    rintro ⟨z,hz,ez⟩
    exact hz (mem_iUnion.mpr ⟨⟨z,ez⟩,mem _⟩)
  obtain ⟨ε,e,b⟩ := isOpen_iff.mp cl.isOpen_compl _ ne
  refine ⟨ε,e,?_⟩
  intro U hn hc he
  have sub : U ⊆ ⋃ a, O a := by
    intro z hz
    exact by_contra fun h' => b (show h.eval z ∈ ball 0 ε from by
      simpa [Metric.mem_ball] using he z hz) ⟨z,h',rfl⟩
  obtain ⟨x,hx⟩ := hn
  obtain ⟨a,ha⟩ := mem_iUnion.mp (sub hx)
  let V := ⋃ b : I, ⋃ _ : a ≠ b, O b
  have dv : Disjoint (O a) V := disjoint_iUnion_right.mpr fun b =>
    disjoint_iUnion_right.mpr (dis a b)
  have uv : U ⊆ O a ∪ V := by
    intro z hz
    obtain ⟨b,zb⟩ := mem_iUnion.mp (sub hz)
    by_cases e : a = b
    · exact Or.inl (e.symm ▸ zb)
    exact Or.inr (mem_iUnion₂.mpr ⟨b,e,zb⟩)
  have h' := hc.subset_or_subset (op a)
    (isOpen_iUnion fun b => isOpen_iUnion fun _ => op b) dv uv
  have hu := h'.resolve_right fun v => Set.disjoint_left.mp dv ha (v hx)
  exact ⟨_,_,fun z hz => (hu hz).1,hb a⟩

end CatLib.Frobenius.Pencil
