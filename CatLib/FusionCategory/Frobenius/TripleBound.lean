/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 06:26:45 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TripleGrowth
public import CatLib.FusionCategory.Frobenius.PairBound

/-! # A rank bound from disjoint triples around the circle -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {n r : ℕ} {S : Finset ℕ}
    {B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)} [FiniteDimensional ℂ B]
    {β : cocycles₁ B} {x : S → B}
local notation "T" => bothEnds (S := S) n r
local notation "F" => delta (homogeneous β)
local notation "v" => (fun i => (x i,(1 : ℂ)))

local notation "K" => markKernel β

namespace WindowWitness
variable (w : WindowWitness B β x)
include w

theorem count_triples (size : 7 ≤ S.card) (t : ℕ → S)
    (inj : ∀ i j, i < S.card → j < S.card → t i = t j → i = j)
    (gap : ∀ k < S.card, CyclicGap (t k) (t (k+1))) (g : Gap (t 0) (t 1))
    (base : finrank ℂ (K {t 0,t 1,t 2,t 3}) + 4 ≤ finrank ℂ B + 1) :
    S.card + (S.card - 4) / 3 ≤ finrank ℂ B + 1 := by
  have := w.count_pairs size t inj gap g base
  omega

theorem triple_bound (size : 7 ≤ S.card) :
    S.card + (S.card - 4) / 3 ≤ finrank ℂ B + 1 := by
  have := w.pair_bound size
  omega

end WindowWitness
end CatLib.Frobenius.External.Chord

namespace CatLib.Frobenius.External
open Boundary Disk.Cuts Module groupCohomology

theorem boundary_triples {n r d : ℕ} {S : Finset ℕ}
    (hr : 0 < r) (ok : S ⊆ Finset.Icc 1 n)
    (size : 7 ≤ S.card) (rank : d + 1 < S.card + (S.card-4)/3) : FaceDetection n r S d := by
  exact boundary_pairs hr ok size (by omega)

end CatLib.Frobenius.External
