/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:18:26 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PathEntries
public import CatLib.FusionCategory.FusionMultiplicity.VertexEquiv

/-! # Transport of canonical slot bases

Identify the tensor units by the given tensor functor's unit constraint.
This makes transport of the slot bases a *normalized* basis change, even
at vertices of repeated multiplicity.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoordinates
open CategoryTheory MonoidalCategory FusionChannels FusionMultiplicity FusionMultiplicity.Rules
open CatLib.Recoupling
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} {k : Type} [Field k] (P Q : N.RigidForm k)

theorem slot_left (a : I) (i : Active N N.unit a a) :
    slotBasis N k N.unit a a i = (λ_ (P.line a)).inv := by
  obtain ⟨i,hi⟩ := i
  have h : i = N.unitSlot := by simpa [N.unit_left] using hi
  subst i
  apply (homFromLine a _).injective
  exact slot_gen N k _ _ _ _

theorem slot_right (a : I) (i : Active N a N.unit a) :
    slotBasis N k a N.unit a i = (ρ_ (P.line a)).inv := by
  obtain ⟨i,hi⟩ := i
  have h : i = N.unitSlot := by simpa [N.unit_right] using hi
  subst i
  apply (homFromLine a _).injective
  exact slot_gen N k _ _ _ _

variable (F : P.Space ⥤ Q.Space) [F.Monoidal] [F.Full] [F.Faithful] [F.Additive] [F.Linear k]
    (j : ∀ a, F.obj (P.line a) ≅ Q.line a)

/-- Vertex bases on the target obtained by transporting the source bases. -/
def transportedSlots : Bases N k := fun a b c =>
  (slotBasis N k a b c).map (vertexEquiv F k (j a) (j b) (j c))

theorem transportedSlots_apply (a b c : I) (i : Active N a b c) :
    transportedSlots P Q F j a b c i =
      mapVertex F (j a) (j b) (j c) (slotBasis N k a b c i) := by
  rw [transportedSlots,Module.Basis.map_apply]
  exact vertexEquiv_apply F k (j a) (j b) (j c) _

theorem normalized_transport (hu : j N.unit = (Functor.Monoidal.εIso F).symm) :
    Normalized (transportedSlots P Q F j) := by
  intro a b c h
  apply DFunLike.ext
  intro i
  rw [transportedSlots_apply]
  rcases h with rfl|rfl
  · obtain ⟨rfl,_⟩ : b = c ∧ i.val = N.unitSlot := by simpa [N.unit_left] using i.property
    rw [hu,slot_left P]
    exact mapVertex_left F (j b)
  · obtain ⟨rfl,_⟩ : a = c ∧ i.val = N.unitSlot := by simpa [N.unit_right] using i.property
    rw [hu,slot_right P]
    exact mapVertex_right F (j a)

variable [IsAlgClosed k]

theorem map_enter (a b c : I) (i : M) :
    mapVertex F (j a) (j b) (j c) (enter P (slotBasis N k) a b c i) =
      enter Q (transportedSlots P Q F j) a b c i := by
  simp only [enter]
  split
  · exact (transportedSlots_apply P Q F j a b c _).symm
  · simp [mapVertex]

theorem map_leftIn (a b c d : I) (x : Path I M) :
    mapTree F (j a) (j b) (j c) (j d) (leftIn P (slotBasis N k) a b c d x ≫
      (α_ (P.line a) (P.line b) (P.line c)).hom) =
    leftIn Q (transportedSlots P Q F j) a b c d x ≫
      (α_ (Q.line a) (Q.line b) (Q.line c)).hom := by
  simp only [leftIn,MonoidalCategory.tensorHom_id,Category.assoc]
  rw [mapTree_left _ _ _ _ _ (j x.1),map_enter,map_enter]

theorem map_rightIn (a b c d : I) (x : Path I M) :
    mapTree F (j a) (j b) (j c) (j d) (rightIn P (slotBasis N k) a b c d x) =
      rightIn Q (transportedSlots P Q F j) a b c d x := by
  simp only [rightIn,id_tensorHom]
  rw [mapTree_right _ _ _ _ _ (j x.1),map_enter,map_enter]

end CatLib.Frobenius.BraidCoordinates
