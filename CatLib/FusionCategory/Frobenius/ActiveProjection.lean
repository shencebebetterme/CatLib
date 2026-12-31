/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 00:02:57 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ActiveMask
public import CatLib.FusionCategory.Frobenius.ParallelContraction

/-! # The active quotient and its universal property for centerless images -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Association
open ArtinBraid Disk Disk.Intervals Sphere BraidPadding Disk.Cuts
variable {n m a b i j k r : ℕ}

namespace Delete
open External External.Chord
variable {A : Finset ℕ}

def active (r : ℕ) (ok : A ⊆ Finset.Icc 1 n) :
    orderedMoving (n := n) r 1 A →* Ordered r A.card :=
  (orderedMap (mask ok) r).comp (orderedMoving (n := n) r 1 A).subtype

variable (e : (Finset.Icc 1 A.card : Finset ℕ) ≃o A)

theorem active_edge (r : ℕ) (ok : A ⊆ Finset.Icc 1 n)
    {i j : Finset.Icc 1 A.card} (ij : i < j) :
    active r ok (edge n r (e i) (e j)) = projection r _ (between A.card i j) := by
  change orderedMap (mask ok) r (edge n r (e i) (e j)).val = _
  rw [edge_val n r (e.strictMono ij),reorder_one,
    between_map _ r (e.strictMono ij) (Finset.mem_Icc.mp (ok (e j).property)).2
      (by rw [ordered_count e ok,ordered_count e ok]; exact ij),
    ordered_count e ok,ordered_count e ok]

theorem active_onto (r : ℕ) (ok : A ⊆ Finset.Icc 1 n) : Surjective (active r ok) := by
  let e := ((Finset.Icc 1 A.card).orderIsoOfFin (k := A.card) (by
    rw [Nat.card_Icc]; omega)).symm.trans (A.orderIsoOfFin rfl)
  have h : ⊤ ≤ (active r ok).range := by
    rw [← orderedMoving_top A.card r,orderedMoving,Subgroup.closure_le]
    rintro _ ⟨i,hi,j,hj,ij,rfl⟩
    rw [reorder_one]
    exact ⟨_,active_edge e r ok (show (⟨i,hi⟩ : Finset.Icc 1 A.card) < ⟨j,hj⟩ from ij)⟩
  exact fun x => h (Subgroup.mem_top x)

/-- The twist on every retained interval is preserved, so the map
constructed by cabling factors the given quotient through deletion. -/
theorem factor {G : Type} [Group G] (ok : A ⊆ Finset.Icc 1 n) (pos : 0 < A.card)
    (f : orderedMoving (n := n) r 1 A →* G) (onto : Surjective f)
    (center : ∀ u : G, (∀ v, Commute v u) → u = 1) :
    ∃ q : Ordered r A.card →* G, Surjective q ∧ q.comp (active r ok) = f := by
  obtain ⟨e,q,u,z⟩ := Double.contract ok rfl pos f onto center
  refine ⟨q,u,MonoidHom.ext fun x => ?_⟩
  suffices ⊤ ≤ (q.comp (active r ok)).eqLocus f from this (Subgroup.mem_top x)
  apply Chord.generated
  intro a b ab
  obtain ⟨a,rfl⟩ := e.surjective a
  obtain ⟨b,rfl⟩ := e.surjective b
  have i := e.lt_iff_lt.mp ab
  change q (active r ok (edge n r (e a) (e b))) = _
  rw [active_edge e _ ok i,z a b i]

end Delete

end Association

end CatLib.Frobenius.Growth
