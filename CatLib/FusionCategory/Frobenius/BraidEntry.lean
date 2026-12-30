/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 04:59:15 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SlotFrames
public import CatLib.FusionCategory.Frobenius.BraidTransport

/-! # Measuring the new braiding matrix by closing two slots -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoordinates
open CategoryTheory MonoidalCategory FusionChannels FusionMultiplicity FusionMultiplicity.Rules
open Module Matrix VertexGauge
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} {k : Type} [Field k] [IsAlgClosed k] (P : N.RigidForm k)

open FusionTree TreeFrame
attribute [local instance] RigidForm.fusion

attribute [local instance] line_simple
open Semisimple

theorem reference_coeff (f : ∀ a d : I, pair N k a d ⟶ pair N k d a)
    (a d c : I) (i : Active N a d c) (j : Active N d a c) :
    simpleScalar k (P.line c)
      ((reference P a d).col c i ≫ f a d ≫ (reference P d a).row c j) =
        entries N f (a,d,c,i.val,j.val) := by
  rw [← Category.assoc]
  let y : P.line c ⟶ P.line d ⊗ P.line a := (reference P a d).col c i ≫ f a d
  let r : Basis (Active N d a c) k (P.line c ⟶ P.line d ⊗ P.line a) :=
    slotBasis N k d a c
  have he : simpleScalar k (P.line c) (y ≫ projection r j) = r.repr y j := by
    change simplePairingEquiv k (P.line c) _ (projection r j) y = _
    rw [projection,LinearEquiv.apply_symm_apply]
    rfl
  refine he.trans ?_
  change (slotBasis N k d a c).repr (slotBasis N k a d c i ≫ f a d) j = _
  rw [slot_repr,component_comp,slot_gen]
  rfl

theorem braid_coeff (B : BraidedCategory P.Space) (b : Bases N k) (hb : Normalized b)
    (a d c : I) (i : Active N a d c) (j : Active N d a c) :
    simpleScalar k (P.line c)
      ((vertices P b a d).col c i ≫ (B.braiding (P.line a) (P.line d)).hom ≫
        (vertices P b d a).row c j) =
      (data N).act (gauge b) (braid P.data B) (a,d,c,i.val,j.val) := by
  unfold braid
  rw [← entries_change,← reference_coeff P,col P b hb,row P b hb]
  simp only [Category.assoc]
theorem vertex_coeff (g : N.VertexGauge k) (a d c : I)
    (i j : Active N a d c) :
    simpleScalar k (P.line c)
      ((reference P a d).col c i ≫ tensorator g (P.line a) (P.line d) ≫
        (reference P a d).row c j) =
      (N.vertexAction k a d c g).val i j := by
  let r : Basis (Active N a d c) k (P.line c ⟶ P.line a ⊗ P.line d) :=
    slotBasis N k a d c
  rw [← Category.assoc]
  change simplePairingEquiv k (P.line c) _ (projection r j)
    ((reference P a d).col c i ≫ tensorator g (P.line a) (P.line d)) = _
  rw [projection,LinearEquiv.apply_symm_apply]
  change (slotBasis N k a d c).repr
    (slotBasis N k a d c i ≫ tensorator g (GradedVec.line k a) (GradedVec.line k d)) j = _
  rw [tensorator_slot]
  simp [-slotBasis_apply,Finsupp.finsetSum_apply,Basis.repr_self,Finsupp.single_apply]

theorem vertex_forward (b : Bases N k) (hb : Normalized b) (a d c : I)
    (i j : Active N a d c) :
    simpleScalar k (P.line c)
      ((vertices P b a d).col c i ≫ (reference P a d).row c j) =
      (N.vertexAction k a d c (gauge b)).val i j := by
  rw [col P b hb,Category.assoc,vertex_coeff]

theorem vertex_backward (b : Bases N k) (hb : Normalized b) (a d c : I)
    (i j : Active N a d c) :
    simpleScalar k (P.line c)
      ((reference P a d).col c i ≫ (vertices P b a d).row c j) =
      (N.vertexAction k a d c (gauge b)⁻¹).val i j := by
  rw [row P b hb,vertex_coeff]


end CatLib.Frobenius.BraidCoordinates
