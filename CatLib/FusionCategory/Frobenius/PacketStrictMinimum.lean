/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 12:20:43 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketCoherentSpan
public import CatLib.FusionCategory.Frobenius.PacketSharpTwist

/-! # Eliminating the minimum dimension for every target of the first packet -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {n r : ℕ} {S : Finset ℕ}
    {p q c : S} (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
local notation "D" => packetStep (S := S) n r p q
local notation "N" => packet (n := n) r p q
local notation "T" => bothEnds (S := S) n r
open Defect
local notation "G" => orderedMoving (n := n) r 1 S

variable {W : Type} [AddCommGroup W] [Module ℂ W] {M : S → End ℂ W}

namespace Extremal
open Defect

variable {B} [FiniteDimensional ℂ B] [FiniteDimensional ℂ W] {b : cocycles₁ B} {x : S → B}
    (w : WindowWitness B b x) (pq : Gap p q) (qc : Gap q c)
    (first : ∀ j : S, p ≤ j)
include w pq qc first

theorem target_minimum (f : intertwining B p q M) (ne : f ≠ 0) :
    S.card - 2 ≤ finrank ℂ W := by
  have pos : 0 < finrank ℂ (intertwining B p q M) := by
    apply Submodule.one_le_finrank_iff.mpr
    intro z
    exact ne (Subtype.ext (show f.val = 0 from z.le f.property))
  have h := (Nat.le_mul_of_pos_right _ pos).trans_lt (strict w pq qc first M pos)
  omega

theorem minimum_onto (small : finrank ℂ W ≤ S.card - 2)
    (f : intertwining B p q M) (ne : f ≠ 0) : Function.Surjective f.val := by
  let R := LinearMap.range f.val
  have keep (i : S) : ∀ v ∈ R, M i v ∈ R := by
    rintro _ ⟨z,rfl⟩
    exact ⟨_,f.property i z⟩
  let L := fun i => (M i).restrict (keep i)
  let g : intertwining B p q L :=
    ⟨f.val.rangeRestrict,fun i v => Subtype.ext (f.property i v)⟩
  have nz : g ≠ 0 := by
    intro e
    apply ne
    apply Subtype.ext
    apply LinearMap.ext
    intro v
    exact congrArg Subtype.val (DFunLike.congr_fun (congrArg Subtype.val e) v)
  apply LinearMap.range_eq_top.mp
  exact Submodule.eq_of_le_of_finrank_le le_top
    ((finrank_top ℂ W).le.trans (small.trans (target_minimum w pq qc first g nz)))

theorem no_small_invariant (f : intertwining B p q M) (onto : Function.Surjective f.val)
    (X : Submodule ℂ W) (stable : ∀ j ∈ active p q, Keeps (M j) X)
    (short : finrank ℂ X < finrank ℂ W) :
    S.card - 2 + finrank ℂ X ≤ finrank ℂ W := by
  have keep (i : S) : X ≤ X.comap (M i) := by
    intro v hv
    by_cases off : i = p ∨ i = q
    · obtain ⟨a,rfl⟩ := onto v
      have e := difference b (D i) a 0
      rw [inactive w pq i off,inactive w pq i off,sub_zero] at e
      change M i (f.val a) ∈ X
      rwa [← f.property,← e]
    exact stable i (by simp [active,(not_or.mp off).1,(not_or.mp off).2]) v hv
  let L := fun i => X.mapQ X (M i) (keep i)
  let g : intertwining B p q L := ⟨X.mkQ.comp f.val,fun j v => congrArg X.mkQ (f.property j v)⟩
  have nz : g ≠ 0 := by
    intro e
    have full : X = ⊤ := by
      apply top_unique
      intro v _
      obtain ⟨a,rfl⟩ := onto v
      exact (Submodule.Quotient.mk_eq_zero X).mp (DFunLike.congr_fun (congrArg Subtype.val e) a)
    rw [full,finrank_top] at short
    exact short.false
  exact (Nat.add_le_add_right (target_minimum w pq qc first g nz) _).trans_eq
    X.finrank_quotient_add_finrank

theorem strict_minimum (seven : 7 ≤ S.card) (f : intertwining B p q M) (ne : f ≠ 0) :
    S.card - 2 < finrank ℂ W := by
  by_contra! small
  have dim := Nat.le_antisymm small (target_minimum w pq qc first f ne)
  have onto := minimum_onto w pq qc first small f ne
  obtain ⟨I,h⟩ := projected_coherent w pq qc first seven dim f onto
  obtain ⟨X,pos,le,stable⟩ := h.invariant
  have := no_small_invariant w pq qc first f onto X stable (by omega)
  omega

end Extremal
end CatLib.Frobenius.External.Chord.PacketTest
