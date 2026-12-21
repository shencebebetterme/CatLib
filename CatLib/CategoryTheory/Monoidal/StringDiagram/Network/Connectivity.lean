/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 03:37:41 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.StringDiagram.Network.Incidence

/-! # Two-colorings and undirected connected components -/
@[expose] public section
noncomputable section
namespace CatLib.StringDiagram
open CategoryTheory MonoidalCategory Category Boundary
set_option backward.isDefEq.respectTransparency false
universe u
variable {I : Type u}
variable {a b x y z w : Boundary I}
open Diagram Colors
open scoped Classical
namespace Network
variable (G : Network a b)

def edge (i j : G.V) : Prop := (i,j) ∈ G.edges

def Connected := Nonempty G.V ∧ ∀ i j, Relation.EqvGen G.edge i j

/-- Euler's tree criterion for the connected incidence multigraph. -/
def Tree := G.Connected ∧ G.edges.length + 1 = Fintype.card G.V

abbrev Part := Quot G.edge

instance partsFinite : Fintype G.Part := Fintype.ofSurjective (Quot.mk G.edge)
  (fun _ => Quot.exists_rep _)

def assignments : {f : G.V → Bool // Respects f G.edges} ≃ (G.Part → Bool) where
  toFun f := Quot.lift f.val (fun i j h => f.property (i,j) h)
  invFun g := ⟨g ∘ Quot.mk G.edge,fun p h => congrArg g (Quot.sound h)⟩
  left_inv _ := rfl
  right_inv _ := by funext p; induction p using Quot.ind; rfl

theorem connected_iff : G.Connected ↔ Fintype.card G.Part = 1 := by
  rw [Fintype.card_eq_one_iff]
  constructor
  · rintro ⟨⟨i⟩,h⟩
    refine ⟨Quot.mk _ i,?_⟩
    intro p
    induction p using Quot.ind with
    | _ j => exact Quot.eqvGen_sound (h j i)
  · rintro ⟨p,h⟩
    obtain ⟨i,rfl⟩ := Quot.exists_rep p
    exact ⟨⟨i⟩,fun x y => Quot.eqvGen_exact ((h _).trans (h _).symm)⟩

theorem mass_matrix : mass G.matrix = 2 ^ Fintype.card G.Part := by
  have h (u : G.V → Bool) :
      ∑ i, ∑ j, G.val u i j = if Respects u G.edges then 1 else 0 := by
    by_cases t : Respects u G.edges
    · simp [val,t,ite_and]
    · simp [val,t]
  have w : mass G.matrix = ∑ u, ∑ i, ∑ j, G.val u i j := by
    unfold mass matrix
    simp_rw [Finset.sum_comm (s := Finset.univ (α := (b.obj (palette I)).carrier))
      (t := Finset.univ (α := G.V → Bool))]
    rw [Finset.sum_comm]
  rw [w]
  simp_rw [h]
  rw [← Fintype.card_bool,← Fintype.card_fun,← Fintype.card_congr G.assignments,
    Fintype.card_subtype]
  simp

end Network
namespace Diagram
variable (s : Diagram I a b)

theorem count_components : s.colorings = 2 ^ Fintype.card s.network.Part := by
  rw [← Network.mass_matrix,network_matrix]; rfl

theorem connected_iff : s.network.Connected ↔ s.colorings = 2 := by
  rw [Network.connected_iff,count_components]
  exact ⟨fun h => by rw [h,pow_one],fun h =>
    Nat.pow_right_injective (by decide : 1 < 2) (h.trans (pow_one _).symm)⟩

theorem tree_iff : s.network.Tree ↔ s.colorings = 2 ∧ s.excess = 0 := by
  rw [Network.Tree,connected_iff,network_excess]
  omega

theorem connected_contraction (h : s.network.Connected) :
    ∃ t : Diagram I a b, Block.mk s = Block.mk t ∧ t.Connected :=
  contract ((s.connected_iff).mp h)

theorem tree_contraction (h : s.network.Tree) :
    ∃ t : Diagram I a b, Block.mk s = Block.mk t ∧ t.Tree :=
  contract_tree ((s.tree_iff).mp h).1 ((s.tree_iff).mp h).2

/-- McCurdy–Street, Theorem 3.1. -/
theorem separable_iff_connected : s.SeparableInvariant ↔ s.network.Connected :=
  separable_iff.trans s.connected_iff.symm

/-- McCurdy–Street, Theorem 3.3. -/
theorem frobenius_iff_tree : s.FrobeniusInvariant ↔ s.network.Tree :=
  frobenius_iff.trans s.tree_iff.symm

end Diagram
end CatLib.StringDiagram
