/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:02:00 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DynkinRank
public import CatLib.FusionCategory.Frobenius.DynkinTransport
public import CatLib.Models.SlTwo.ExtensionRank

/-! # The ADE restriction on SU(2) extension graphs

At the specified Coxeter number, the rank of an extension rules out the
forks with an odd number of vertices and the exceptional diagram E₇.
This concerns the graph of the action on simple right modules, not just
the associated modular invariant.
-/

@[expose] public section
namespace CatLib
open CategoryTheory MonoidalCategory
open scoped Classical MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
universe u

namespace RootedGraph

/-- The ADE graph has neither the rank and height of an odd D diagram nor
those of E₇. The counting lemmas below give the arm formulation. -/
structure IsExtensionDiagram (G : RootedGraph.{u}) (h : ℕ) : Prop where
  shape : ∃ p, G.IsADEAt p h
  even : ∀ n, h = 2*(n+3) → Fintype.card G.V = n+4 → Even (n+4)
  ne_seven : h = 18 → Fintype.card G.V ≠ 7

variable {G : RootedGraph.{u}} {p x y z : G.V}

theorem IsExtensionDiagram.even_fork {n : ℕ} (t : G.IsExtensionDiagram (2*(n+3)))
    (all : G.neighbors p = {x,y,z}) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (a : G.Arm p x 0) (b : G.Arm p y 0) (c : G.Arm p z n) : Even (n+4) :=
  t.even n rfl (by simpa using card_trivalent all xy xz yz a b c)

theorem IsExtensionDiagram.no_e7 (t : G.IsExtensionDiagram 18)
    (all : G.neighbors p = {x,y,z}) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (a : G.Arm p x 0) (b : G.Arm p y 1) (c : G.Arm p z 2) : False :=
  t.ne_seven rfl (card_trivalent all xy xz yz a b c)

end RootedGraph

namespace SlTwo.SU2
variable {k : ℕ} (hk : 1 ≤ k) (A : SU2 k) [MonObj A]
    (ht : (RibbonCategory.ribbon (C:=SU2 k)).θ.hom.app A = 𝟙 A)

/-- The nonzero entries of the adjacency matrix count simple constituents
of the spin-half action on the category of all right modules. -/
def HasExtensionGraph (hk : 1 ≤ k) (A : SU2 k) [MonObj A] : Prop :=
  ∃ (G : RootedGraph.{1}) (e : SimpleClass (RightModules A) ≃ G.V),
    G.IsExtensionDiagram (k+2) ∧ ∀ i j, G.adj (e i) (e j) =
      Module.finrank ℂ (j.rep ⟶ line k ⟨1,Nat.lt_succ_of_le hk⟩ ⊙ₗ i.rep)

include ht in
/-- The vacuum support excludes the forbidden ranks for any labeling of
an ADE diagram by the simple modules. -/
theorem extension_diagram_of_shape (h : IsConnectedEtaleAlgebraObject ℂ A)
    {G : RootedGraph.{u}} (e : SimpleClass (RightModules A) ≃ G.V)
    (shape : ∃ p, G.IsADEAt p (k+2)) : G.IsExtensionDiagram (k+2) := by
  have card : Nat.card (SimpleClass (RightModules A)) = Fintype.card G.V :=
    (Nat.card_congr e).trans Nat.card_eq_fintype_card
  obtain ⟨s,support,_⟩ := extension_support_rank A h ht
  refine ⟨shape,?_,?_⟩
  · intro n hn count
    rw [Nat.even_iff]
    rcases support with h|h|h|h <;> omega
  · intro height
    rcases support with h|h|h|h <;> omega

include ht in
theorem extension_graph (h : IsConnectedEtaleAlgebraObject ℂ A) : HasExtensionGraph hk A := by
  obtain ⟨G,e,shape,adj⟩ := ade_rightModules hk A h.1.2 h.2
  exact ⟨G,e,extension_diagram_of_shape A ht h e shape,adj⟩

include ht in
/-- A presentation by a graph in the lowest universe, with no change
to the adjacency coefficients. -/
theorem extension_graph_small (h : IsConnectedEtaleAlgebraObject ℂ A) :
    ∃ (G : RootedGraph.{0}) (e : SimpleClass (RightModules A) ≃ G.V),
      G.IsExtensionDiagram (k+2) ∧ ∀ i j, G.adj (e i) (e j) =
        Module.finrank ℂ (j.rep ⟶ line k ⟨1,Nat.lt_succ_of_le hk⟩ ⊙ₗ i.rep) := by
  obtain ⟨G,e,shape,adj⟩ := (ade_rightModules hk A h.1.2 h.2).small
  exact ⟨G,e,extension_diagram_of_shape A ht h e shape,adj⟩

end SlTwo.SU2
end CatLib
