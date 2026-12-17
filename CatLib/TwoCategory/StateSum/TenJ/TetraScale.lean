/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:25:30 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.TenJ.EdgeTransport
public import CatLib.TwoCategory.StateSum.TenJ.EdgeHom
public import CatLib.TwoCategory.StateSum.TenJ.ScaledCup
public import CatLib.TwoCategory.StateSum.TenJ.EdgeScale

/-! # The tetrahedron factor under a change of edge representatives

Douglas–Reutter, proof of Lemma 4.1.5. Both associator spaces change
by concrete linear equivalences. The trace pairing acquires the four
outer trace factors. Pulling back the canonical tensor contributes the
inverse of their product.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum.TenJ.Tetra.Rebase
open CategoryTheory Bicategory Gray
set_option backward.isDefEq.respectTransparency false
variable {B : Type*} [Bicategory B] [Strict B] {G : MonoidStructure B}
    {q : Tetra G} (d : q.Rebase)

/-- Change the three short edges together. -/
def inputEquivalence : Bicategory.Equivalence d.target.input q.input :=
  tensorEdges (tensorEdges d.h01 d.h12 G) d.h23 G

variable (k : Type*) [Field k] [IsAlgClosed k]
    [∀ X Y : B, Abelian (X ⟶ Y)] [∀ X Y : B, Linear k (X ⟶ Y)]
    [FinitePresemisimple k B]

/-- Positive associator spaces transform by bending both endpoints. -/
def pos : q.Pos ≃ₗ[k] d.target.Pos :=
  edgeHom d.inputEquivalence d.h03 k d.left d.right

/-- On negative associators the two boundary isomorphisms are exchanged. -/
def neg : q.Neg ≃ₗ[k] d.target.Neg :=
  edgeHom d.inputEquivalence d.h03 k d.right d.left

variable [SimpleObject G.unit] [SimpleObject q.e01] [SimpleObject q.e12]
    [SimpleObject q.e23] [SimpleObject q.e03] [SimpleObject d.x01] [SimpleObject d.x12]
    [SimpleObject d.x23] [SimpleObject d.x03]
    (S : Surface G) (lin : TensorLinear k G)

/-- Neither diagonal of the tetrahedron appears in the scale factor. -/
def factor : kˣ :=
  Edge.scale k S d.h01 * Edge.scale k S d.h12 * Edge.scale k S d.h23 * Edge.scale k S d.h03

variable {S} (c : S.Circular)
include c

/-- The pairing changes by λ₀₁ λ₁₂ λ₂₃ λ₀₃. -/
theorem pairing (u : q.Pos) (v : q.Neg) :
    (S.trace k lin d.target.input d.target.e03).contraction d.target.left d.target.right
        (d.neg k v) (d.pos k u) =
      ↑(d.factor k S) * (S.trace k lin q.input q.e03).contraction q.left q.right v u := by
  have h := S.transfer_map_scalar k lin
    (S.transfer_map_scalar k lin (S.planar.transfer_rightDim k d.h01.hom)
      (S.planar.transfer_rightDim k d.h12.hom))
    (S.planar.transfer_rightDim k d.h23.hom)
  exact edgeHom_pair d.inputEquivalence d.h03 k d.left d.right c lin _ h u v

/-- The transformation rule for the 3-simplex contribution as a map out of the field. -/
theorem copairing :
    TensorProduct.map (d.pos k).toLinearMap (d.neg k).toLinearMap ∘ₗ
      q.copairing S.planar lin (bends S) =
    (d.factor k S : k) • d.target.copairing S.planar lin (bends S) := by
  apply Tetra.copairing_congr_scale S lin q d.target (d.pos k) (d.neg k) (d.factor k S)
  intro u v
  simpa only [CyclicTrace.contraction_apply] using d.pairing k lin c u v

/-- With the original state spaces as coordinates, the new copairing is
the inverse multiple of the transported one. -/
theorem copairing_scale :
    d.target.copairing S.planar lin (bends S) =
      (d.factor k S : k)⁻¹ • (TensorProduct.map (d.pos k).toLinearMap (d.neg k).toLinearMap ∘ₗ
        q.copairing S.planar lin (bends S)) := by
  rw [d.copairing k lin c, inv_smul_smul₀ (d.factor k S).ne_zero]

end CatLib.TwoCategory.StateSum.TenJ.Tetra.Rebase
