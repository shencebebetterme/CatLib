/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 03:32:39 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.StringDiagram.Network.Move

/-! # The incidence multigraph and its two-color matrix -/
@[expose] public section
noncomputable section
namespace CatLib.StringDiagram
open CategoryTheory MonoidalCategory Category Boundary
set_option backward.isDefEq.respectTransparency false
universe u
variable {I : Type u}
variable {a b x y z w : Boundary I}

structure Network {I : Type u} (a b : Boundary I) where
  V : Type
  [finite : Fintype V]
  edges : List (V × V)
  input : Ports V a
  output : Ports V b

attribute [instance] Network.finite

open Diagram Colors
open scoped Classical
namespace Network
variable (G : Network a b)

def weight : ℤ := (G.edges.length : ℤ) + b.width - Fintype.card G.V

def val (u : G.V → Bool) (i : (a.obj (palette I)).carrier) (j : (b.obj (palette I)).carrier) : ℕ :=
  if Respects u G.edges ∧ G.input.read u = i ∧ G.output.read u = j then 1 else 0

def matrix : a.obj (palette I) ⟶ b.obj (palette I) := fun i j => ∑ u, G.val u i j

def box (a b : Boundary I) : Network a b where
  V := Unit
  edges := []
  input := .constant () a
  output := .constant () b

def null : Network (I := I) .empty .empty where
  V := Empty
  edges := []
  input := .empty
  output := .empty

def wire (i : I) : Network (.wire i) (.wire i) where
  V := Unit
  edges := []
  input := .wire ()
  output := .wire ()

def tensor (H : Network x y) : Network (a ⋆ᵇ x) (b ⋆ᵇ y) where
  V := G.V ⊕ H.V
  edges := G.edges.map (Prod.map Sum.inl Sum.inl) ++ H.edges.map (Prod.map Sum.inr Sum.inr)
  input := .pair (G.input.map Sum.inl) (H.input.map Sum.inr)
  output := .pair (G.output.map Sum.inl) (H.output.map Sum.inr)

def seq (H : Network b y) : Network a y where
  V := G.V ⊕ H.V
  edges := G.edges.map (Prod.map Sum.inl Sum.inl) ++ H.edges.map (Prod.map Sum.inr Sum.inr) ++
    (G.output.map Sum.inl).edges (H.input.map Sum.inr)
  input := G.input.map Sum.inl
  output := H.output.map Sum.inr

def reframe (p : Move I x a) (q : Move I b y) : Network x y where
  V := G.V
  edges := G.edges
  input := ((Ports.move G.V p).choose_spec.2.2 G.input).choose
  output := ((Ports.move G.V q).choose_spec.2.1 G.output).choose

@[simp] theorem weight_box (a b : Boundary I) : (box a b).weight = (b.width : ℤ) - 1 := by
  simp [weight,box]

@[simp] theorem weight_null : (null (I := I)).weight = 0 := by simp [weight,null,width]

@[simp] theorem weight_wire (i : I) : (wire i).weight = 0 := by simp [weight,wire,width]

@[simp] theorem weight_tensor (H : Network x y) : (G.tensor H).weight = G.weight + H.weight := by
  simp [weight,tensor,width]; omega

@[simp] theorem weight_seq (H : Network b y) : (G.seq H).weight = G.weight + H.weight := by
  simp [weight,seq]; omega

@[simp] theorem weight_reframe (p : Move I x a) (q : Move I b y) :
    (G.reframe p q).weight = G.weight := by simp [weight,reframe,q.width]

theorem matrix_reframe (p : Move I x a) (q : Move I b y) :
    (G.reframe p q).matrix = (p.iso (palette I)).hom ≫ G.matrix ≫ (q.iso (palette I)).hom := by
  let P := Ports.move G.V p
  let Q := Ports.move G.V q
  funext i j
  rw [P.choose_spec.1,Q.choose_spec.1,perm_comp,comp_perm]
  change (∑ u : G.V → Bool, (G.reframe p q).val u i j) = ∑ u, G.val u _ _
  refine Finset.sum_congr rfl fun u _ => ?_
  have A := (P.choose_spec.2.2 G.input).choose_spec u
  have B := (Q.choose_spec.2.1 G.output).choose_spec u
  simp only [val,reframe,A,B,← Equiv.eq_symm_apply,Equiv.symm_symm]

end Network
end CatLib.StringDiagram
