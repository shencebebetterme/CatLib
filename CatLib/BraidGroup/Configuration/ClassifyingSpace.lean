/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:53:37 +08:00
-/
module

public import CatLib.BraidGroup.Configuration.Combing
public import CatLib.Topology.EilenbergMacLane

/-! # Classifying spaces of braids and pure braids -/

@[expose] public section

open CatLib.ArtinBraid

namespace CatLib.PlaneConfiguration

theorem ordered_classifies_pure (n : ℕ) :
    IsEilenbergMacLaneOne (endpointPerm n).ker (Ordered n) := by
  have := pathConnectedSpace n
  apply IsEilenbergMacLaneOne.of_basepoint
    ((MulEquiv.inv' _).trans (orderedPure n))
  intro y k hk
  have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr hk
  exact subsingleton_homotopyGroup _ n y

theorem unordered_classifies_artin (m : ℕ) :
    IsEilenbergMacLaneOne (GroupOn (m+1)) (Unordered (m+1)) := by
  have := unorderedPathConnected (m+1)
  apply IsEilenbergMacLaneOne.of_basepoint
    ((MulEquiv.inv' _).trans (artinEquiv m).symm)
  intro y k hk
  have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr hk
  exact unordered_aspherical _ _ y

theorem unordered_classifies_loops {n : ℕ} (x : Unordered n) :
    IsEilenbergMacLaneOne (FundamentalGroup (Unordered n) x) (Unordered n) := by
  have := unorderedPathConnected n
  apply IsEilenbergMacLaneOne.of_basepoint (MulEquiv.refl _)
  intro y k hk
  have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.mpr hk
  exact unordered_aspherical _ _ y

end CatLib.PlaneConfiguration
