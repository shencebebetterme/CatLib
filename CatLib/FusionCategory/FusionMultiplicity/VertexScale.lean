/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:01:47 +08:00
-/
module

public import CatLib.FusionCategory.Deformation.AssociatorEquivalence

/-! # Rescaling vertices in the full recoupling gauge group

Changing a trivalent basis by a scalar acts on every occupied slot.
The formula also covers repeated fusion channels, with the same scale
on each basis vector.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.Rules
open Matrix
open scoped Kronecker
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {I M k : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    [CommRing k] (N : Rules I M) (v : I → I → I → kˣ)

def scalarGauge : N.VertexGauge k := fun t =>
  Units.map (Matrix.scalar (N.VertexSlots t)).toMonoidHom (v t.1.1 t.1.2.1 t.1.2.2)

/-- Inactive and unital slots are left unchanged. -/
def slotScale (a b c : I) (i : M) : k :=
  if a ≠ N.unit ∧ b ≠ N.unit ∧ N.allows a b c i then v a b c else 1

omit [Fintype I] in
theorem vertex_scalarGauge (a b c : I) :
    (N.vertexAction k a b c (N.scalarGauge v)).val = diagonal (N.slotScale v a b c) := by
  by_cases h : a ≠ N.unit ∧ b ≠ N.unit
  · rw [vertexAction,dite_eq_left h]
    change Slots.extend (fun i => N.allows a b c i) (Matrix.scalar _ (v a b c).val) = _
    rw [scalar_apply]
    ext i j
    by_cases e : i = j
    · subst j
      by_cases hi : N.allows a b c i <;>
        simp [Slots.extend,diagonal_apply,slotScale,h.1,h.2,hi]
    · simp [Slots.extend,diagonal_apply,e,Subtype.ext_iff]
  · rw [vertexAction,dite_eq_right h]
    ext i j
    simp [slotScale,diagonal_apply,← and_assoc,h,Matrix.one_apply]

variable {N}

/-- Intertwining in terms of the two local vertex actions at each tree. -/
theorem Recoupling.vertex_intertwines (R : N.Recoupling k) (u : N.VertexGauge k)
    (a b c d x y : I) :
    (u • R).forward a b c d x y *
      ((N.vertexAction k b c y u).val ⊗ₖ (N.vertexAction k a y d u).val) =
    ((N.vertexAction k a b x u).val ⊗ₖ (N.vertexAction k x c d u).val) *
      R.forward a b c d x y := by
  rw [Recoupling.smul_forward]
  unfold gaugeForward
  exact Slots.changeBasis_intertwines (N.leftGauge k a b c d x u)
    (N.rightGauge k a b c d y u) (R.forward a b c d x y)

theorem Recoupling.scalarGauge_entry (R : N.Recoupling k) (a b c d : I) (p q : Path I M) :
    (N.scalarGauge v • R).F a b c d p q *
      (N.slotScale v b c q.1 q.2.1 * N.slotScale v a q.1 d q.2.2) =
    (N.slotScale v a b p.1 p.2.1 * N.slotScale v p.1 c d p.2.2) * R.F a b c d p q := by
  have e := R.vertex_intertwines (N.scalarGauge v) a b c d p.1 q.1
  simp only [N.vertex_scalarGauge,diagonal_kronecker_diagonal] at e
  have w := congrFun (congrFun e p.2) q.2
  rw [mul_diagonal,diagonal_mul] at w
  exact w

end CatLib.FusionMultiplicity.Rules
