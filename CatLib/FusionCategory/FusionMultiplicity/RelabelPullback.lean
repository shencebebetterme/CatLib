/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:39:34 +08:00
-/
module

public import CatLib.FusionCategory.FusionMultiplicity.Relabel

/-! # Pullback of recouplings along label and slot permutations -/

@[expose] public section
noncomputable section
namespace CatLib.FusionMultiplicity.Rules.Relabel
universe u
variable {I J : Type u} {M : Type} {k : Type u} [DecidableEq I] [DecidableEq J]
  [DecidableEq M] [CommRing k] {N : Rules I M} {P : Rules J M} (e : N.Relabel P)
  [Fintype I] [Fintype J] [Fintype M] (B : P.Recoupling k)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option quotPrecheck false
local notation "r" => e.equiv

/-- Reindex both matrices of a recoupling, including the two vertex slots
on each tree. The pentagon transports by changing each internal edge once. -/
def pullback : N.Recoupling k where
  F a b c d x y := B.F (r a) (r b) (r c) (r d) (e.leftPath a b c d x) (e.rightPath a b c d y)
  G a b c d x y := B.G (r a) (r b) (r c) (r d) (e.leftPath a b c d x) (e.rightPath a b c d y)
  supportF a b c d x y nz := by
    simpa only [leftPath_valid,rightPath_valid] using B.supportF _ _ _ _ _ _ nz
  supportG a b c d x y nz := by
    simpa only [leftPath_valid,rightPath_valid] using B.supportG _ _ _ _ _ _ nz
  rows a b c d x y := by
    have q := B.rows (r a) (r b) (r c) (r d) (e.leftPath a b c d x) (e.leftPath a b c d y)
    rw [← (e.rightPath a b c d).sum_comp,leftPath_valid] at q
    simpa only [Equiv.apply_eq_iff_eq] using q
  columns a b c d x y := by
    have q := B.columns (r a) (r b) (r c) (r d) (e.rightPath a b c d x) (e.rightPath a b c d y)
    rw [← (e.leftPath a b c d).sum_comp,rightPath_valid] at q
    simpa only [Equiv.apply_eq_iff_eq] using q
  triangle a b d i hi q := by
    have l : e.leftPath a N.unit b d (a,N.unitSlot,i) = (r a,P.unitSlot,e.slots a b d i) := by
      change (r a,e.slots a N.unit a N.unitSlot,e.slots a b d i) = _
      rw [e.slots_right]
    have s : e.rightPath a N.unit b d (b,N.unitSlot,i) = (r b,P.unitSlot,e.slots a b d i) := by
      change (r b,e.slots N.unit b b N.unitSlot,e.slots a b d i) = _
      rw [e.slots_left]
    rw [l,e.unit,B.triangle _ _ _ _ ((e.allows a b d i).trans hi),← s]
    simp only [Equiv.apply_eq_iff_eq]
  pentagon a b c d h x p z t i j l m n o := by
    have eq := B.pentagon (r a) (r b) (r c) (r d) (r h) (r x) (r p) (r z) (r t)
      (e.slots a b x i) (e.slots x c p j) (e.slots p d h l) (e.slots c d z m)
      (e.slots b z t n) (e.slots a t h o)
    rw [← (e.rightPath a b c p).sum_comp,← Equiv.sum_comp (e.slots x z h)] at eq
    refine Eq.trans ?_ eq
    refine Finset.sum_congr rfl fun q _ => ?_
    conv_rhs => rw [← Equiv.sum_comp (e.slots q.1 d t)]
    rfl

end CatLib.FusionMultiplicity.Rules.Relabel
