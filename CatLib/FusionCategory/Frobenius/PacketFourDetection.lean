/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 12:02:37 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketMiddle
public import CatLib.FusionCategory.Frobenius.PacketFourSeparation

/-! # The four-reflection tuple cannot occur in a missed first packet -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest.FourReflections
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

local notation "V" => Fin 4 → ℂ

variable {n r : ℕ} {S : Finset ℕ} {p q c : S}
    {B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)} [FiniteDimensional ℂ B]
    {M : S → End ℂ (Fin 4 → ℂ)} (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
    (hr : 0 < r) (irr : B.ρ.IsIrreducible) (pq : Gap p q) (qc : Gap q c)
    (first : ∀ j : S, p ≤ j)
include ok size hr irr pq qc first

/-- Only the actions at three active marks are prescribed. In particular,
there is no condition on the inactive entries of the target tuple. -/
theorem detect_triple {i j k : S} (hi : i ∈ active p q) (hj : j ∈ active p q)
    (hk : k ∈ active p q) (ij : i < j) (jk : j < k)
    {a b d : Fin 4} (ba : b ≠ a) (bd : b ≠ d)
    (mi : M i = motion a) (mj : M j = motion b) (mk : M k = motion d)
    (f : intertwining B p q M) (ne : f ≠ 0) :
    JointOn (fun g : OrderedFace n S => (g.cut r).subtype) B := by
  apply detect_middle ok size hr irr pq qc first hi hj hk ij jk f ne
  rw [mi,mj,mk]
  exact fun _ _ => separated_lines ba bd

theorem detect_reflections (a : S → Fin 4) (inj : Set.InjOn a ↑(active p q))
    (eq : ∀ i ∈ active p q, M i = motion (a i))
    (f : intertwining B p q M) (ne : f ≠ 0) :
    JointOn (fun g : OrderedFace n S => (g.cut r).subtype) B := by
  let A := active p q
  have card : 3 ≤ A.card := by unfold A; rw [active_card pq.lt.ne]; omega
  have pos := Finset.card_pos.mp (show 0 < A.card by omega)
  let i := A.min' pos
  let k := A.max' pos
  have hi : i ∈ A := Finset.min'_mem A pos
  have hk : k ∈ A := Finset.max'_mem A pos
  obtain ⟨j,hj,out⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({i,k} : Finset S).card < A.card from lt_of_le_of_lt Finset.card_le_two card)
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at out
  exact detect_triple ok size hr irr pq qc first hi hj hk
    (lt_of_le_of_ne (A.min'_le j hj) (Ne.symm out.1))
    (lt_of_le_of_ne (A.le_max' j hj) out.2)
    (fun e => out.1 (inj hj hi e)) (fun e => out.2 (inj hj hk e))
    (eq i hi) (eq j hj) (eq k hk) f ne

end CatLib.Frobenius.External.Chord.PacketTest.FourReflections
