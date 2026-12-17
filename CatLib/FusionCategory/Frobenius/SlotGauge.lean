/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 04:56:02 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SlotBasis

/-! # Realizing new vertex bases by a normalized gauge

The rows of each gauge matrix express the new slot generators in
the old basis. Vertex gauges omit the two unit inputs, where equality
of the two bases is required.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoordinates
open CategoryTheory MonoidalCategory FusionChannels FusionMultiplicity FusionMultiplicity.Rules
open Module Matrix VertexGauge
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    (N : Rules I M) (k : Type) [Field k]

abbrev Bases := ∀ a b c, Basis (Active N a b c) k (GradedVec.line k c ⟶ pair N k a b)

variable {N k}

def Normalized (b : Bases N k) := ∀ a d c, a = N.unit ∨ d = N.unit →
  b a d c = slotBasis N k a d c

def transp {J : Type} [Fintype J] [DecidableEq J] (g : (Matrix J J k)ˣ) :
    (Matrix J J k)ˣ :=
  ⟨g.valᵀ,g.invᵀ,by rw [← transpose_mul,g.inv_val,transpose_one],
    by rw [← transpose_mul,g.val_inv,transpose_one]⟩

def gauge (b : Bases N k) : N.VertexGauge k := fun t =>
  transp (transition (slotBasis N k t.1.1 t.1.2.1 t.1.2.2) (b t.1.1 t.1.2.1 t.1.2.2))

theorem gauge_entry (b : Bases N k) (hb : Normalized b)
    (a d c : I) (i j : Active N a d c) :
    (N.vertexAction k a d c (gauge b)).val i j =
      (slotBasis N k a d c).repr (b a d c i) j := by
  rw [vertexAction]
  split
  · change Slots.extend (fun t => N.allows a d c t)
      ((slotBasis N k a d c).toMatrix (b a d c))ᵀ i j = _
    simp [Slots.extend,i.property,j.property,Basis.toMatrix_apply]
  · rename_i h
    have he : a = N.unit ∨ d = N.unit := by tauto
    rw [hb a d c he,Basis.repr_self_apply]
    change (1 : Matrix M M k) i j = _
    simp [Matrix.one_apply,Subtype.ext_iff]

theorem gauge_slot (b : Bases N k) (hb : Normalized b)
    (a d c : I) (i : Active N a d c) :
    slotBasis N k a d c i ≫ tensorator (gauge b) (GradedVec.line k a) (GradedVec.line k d) =
      b a d c i := by
  rw [tensorator_slot]
  simp_rw [gauge_entry b hb]
  exact (slotBasis N k a d c).sum_repr _

end CatLib.Frobenius.BraidCoordinates
