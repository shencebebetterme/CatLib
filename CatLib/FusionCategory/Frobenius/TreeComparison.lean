/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 04:44:33 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TreeBasis
public import Mathlib.LinearAlgebra.Matrix.Basis

/-! # The two bounds for the tree-to-lattice transition matrix

Each forward column is a matrix unit in the lattice basis. Each
inverse row is obtained by pairing the lattice columns with the
opposite unit and dividing by its simple dimension.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open CategoryTheory MonoidalCategory Limits Semisimple FusionCenter Module
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] {I : Type} [Fintype I] {L : I → C}
    {X Y : C} {n m : I → Type} [∀ i, Fintype (n i)] [∀ i, Fintype (m i)]

section Transition

variable {k V J : Type*} [Field k] [AddCommGroup V] [Module k V] [Fintype J]
    [DecidableEq J]

def transition (a b : Basis J k V) : (Matrix J J k)ˣ :=
  ⟨a.toMatrix b,b.toMatrix a,a.toMatrix_mul_toMatrix_flip b,b.toMatrix_mul_toMatrix_flip a⟩

theorem transition_div (a b c : Basis J k V) :
    transition a c * (transition b c)⁻¹ = transition a b :=
  Units.ext (a.toMatrix_mul_toMatrix c b)

end Transition

namespace TreeFrame

variable (k : Type*) [Field k] [IsAlgClosed k] [FusionCategory k C] [∀ i, Simple (L i)]
    (hl : Function.Injective (fun i => SimpleClass.of (L i)))
    (a : TreeFrame L X n) (b : TreeFrame L Y m)

variable (p : PivotalStructure C) (w : AbsoluteValue k ℝ≥0)
    {J : Type} [Fintype J] [DecidableEq J] (e : Pairs n m ≃ J)
    (l : Basis J k (X ⟶ Y))

theorem forward_bound (i j : J) :
    w ((transition l ((a.basis k hl b).reindex e)).val i j) ≤
      basisSize w l (a.unitMap k b (e.symm j)) := by
  change w (l.repr _ i) ≤ _
  rw [Basis.reindex_apply,basis_apply]
  exact basisSize.coord w l _ i

theorem reverse_bound {K : Type} [Fintype K] (r : Basis K k (Y ⟶ X))
    (hp : ∀ f g, w (comparisonTrace k p.iso X (f ≫ g)) ≤ basisSize w l f * basisSize w r g)
    (i j : J) :
    w ((transition l ((a.basis k hl b).reindex e)).inv i j) ≤
      w ((pivotalDimension k p (L (e.symm i).1))⁻¹) *
        basisSize w r (b.unitMap k a (opposite (e.symm i))) := by
  change w (((a.basis k hl b).reindex e).repr (l j) i) ≤ _
  rw [Basis.repr_reindex_apply,← trace_dual k hl a b p]
  refine (hp _ _).trans ?_
  rw [basisSize.smul]
  apply mul_le_of_le_one_left zero_le
  apply Finset.sup_le
  intro t _
  rw [Basis.repr_self_apply]
  split <;> simp

theorem bounded_comparison {K : Type} [Fintype K] (r : Basis K k (Y ⟶ X))
    (hp : ∀ f g, w (comparisonTrace k p.iso X (f ≫ g)) ≤ basisSize w l f * basisSize w r g)
    (base : Basis J k (X ⟶ Y)) (i j : J) :
    let g := transition l base * (transition ((a.basis k hl b).reindex e) base)⁻¹
    w (g.val i j) ≤ basisSize w l (a.unitMap k b (e.symm j)) ∧
    w (g.inv i j) ≤ w ((pivotalDimension k p (L (e.symm i).1))⁻¹) *
      basisSize w r (b.unitMap k a (opposite (e.symm i))) := by
  dsimp only
  rw [transition_div]
  exact ⟨a.forward_bound k hl b w e l i j,a.reverse_bound k hl b p w e l r hp i j⟩

end TreeFrame
end CatLib.Frobenius
