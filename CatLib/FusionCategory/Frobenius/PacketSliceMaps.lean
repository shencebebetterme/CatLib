/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:52:38 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketSlices

/-! # Multiplicity of partial solutions after projection -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {n r : ℕ} {S : Finset ℕ}
    {l p q c : S} (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
local notation "D" => packetStep (S := S) n r p q
local notation "N" => packet (n := n) r p q
local notation "T" => bothEnds (S := S) n r
open Defect



variable {W : Type} [AddCommGroup W] [Module ℂ W]

variable (M : S → End ℂ W) (H : Submodule ℂ W)

/-- An intertwiner is admissible if each shared value, after projection
and a possible global correction, has a partial solution inside H. -/
def sliceMaps (l p q c a j : S) : Submodule ℂ (intertwining B p q M) where
  carrier := {f | ∀ u ∈ sharedValues B l p q c,
    (testValues M (active p q)).mkQ (f.val u) ∈
      (slice M H p q a {j}).map (valueMap M p q a)}
  zero_mem' := fun _ _ => by simp
  add_mem' := by
    intro f g hf hg u hu
    change (testValues M (active p q)).mkQ (f.val u + g.val u) ∈ _
    rw [map_add]
    exact Submodule.add_mem _ (hf u hu) (hg u hu)
  smul_mem' := by
    intro t f hf u hu
    change (testValues M (active p q)).mkQ (t • f.val u) ∈ _
    rw [map_smul]
    exact Submodule.smul_mem _ _ (hf u hu)

variable {B M} [FiniteDimensional ℂ B] [FiniteDimensional ℂ W]
    (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card) (hr : 0 < r)
    (irr : B.ρ.IsIrreducible) (pq : Gap p q) (qc : Gap q c)
    (first : ∀ i : S, p ≤ i) (last : ∀ i : S, i ≤ l)

include ok size hr irr pq qc first last in
theorem slice_bound (lift : CanLift B p q M) (a : S) (J : Finset S) :
    finrank ℂ (slice M H p q a ∅) +
      ∑ j ∈ J, (sliceLoss M H p q a j +
        finrank ℂ (invisible B) * finrank ℂ (sliceMaps B M H l p q c a j)) ≤
      finrank ℂ (slice M H p q a J) := by
  apply slice_count M H a J
  intro j _
  let A := sliceMaps B M H l p q c a j
  apply shared_rank (X := ↥A) (M := M) ok size hr irr pq qc first last lift
    A.subtype A.subtype_injective
  exact fun f => f.property

def SliceTests (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
    {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (M : S → End ℂ W) (l p q c : S) : Prop :=
  ∀ (H : Submodule ℂ W) (a : S) (J : Finset S),
    finrank ℂ (slice M H p q a ∅) +
      ∑ j ∈ J, (sliceLoss M H p q a j + finrank ℂ (sliceMaps B M H l p q c a j)) ≤
      finrank ℂ (slice M H p q a J)

include pq qc first last in
theorem slice_tests {b : cocycles₁ B} {x : S → B} (w : WindowWitness B b x)
    (lift : CanLift B p q M) : SliceTests B M l p q c := by
  let := Defect.finite B w.ok w.size w.level w.irr
  have pos : 0 < finrank ℂ (invisible B) := Submodule.one_le_finrank_iff.mpr (missed w)
  intro H a J
  refine le_trans ?_ (slice_bound H w.ok w.size w.level w.irr pq qc first last lift a J)
  exact Nat.add_le_add_left (Finset.sum_le_sum fun j _ =>
    Nat.add_le_add_left (Nat.le_mul_of_pos_left _ pos) _) _

end CatLib.Frobenius.External.Chord.PacketTest
