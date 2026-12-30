/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:45:50 +08:00
-/
module

public import CatLib.FusionCategory.Witt.UnitarySubgroup
public import CatLib.FusionCategory.Unitarity.CondensationHilbert

/-! # Unitary Witt representatives and maximal condensation

A class admits a representative with a compatible dagger exactly when
its completely anisotropic representative admits a Hilbert model. Thus
it suffices to test a single maximal connected étale algebra, with no
unitarity assumption on the ambient presentation of the Witt class.
-/

@[expose] public section
noncomputable section
namespace CatLib.NondegenerateBraidedFusion
open CategoryTheory MonoidalCategory CondensableAlgebraClass TensorCategory GradedHilbert Witt
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 4096
variable (X : NondegenerateBraidedFusion ℂ)

theorem wittClass_mem_unitarizable_iff (a : IsCompletelyAnisotropic ℂ X.C) :
    X.wittClass ∈ unitarizableSubgroup ↔ Nonempty (UnitaryModel X.C) := by
  refine ⟨fun h => ?_,X.wittClass_mem_unitarizable⟩
  obtain ⟨M,e,p⟩ := (X.exists_representative_iff a (fun M => Nonempty (UnitaryModel M.C))
    (fun _ q _ _ h _ => LocalModules.unitaryModel h q)).mp (mem_unitarizableSubgroup_iff.mp h)
  exact ((isBraidedEquivalent_iff_nonempty ℂ M.C X.C).mpr e).isTensorEquivalent.unitaryModel p

theorem wittClass_mem_unitarizable_iff_local {A : X.C} [MonObj A]
    (h : IsConnectedEtaleAlgebraObject ℂ A) (m : IsMax (of h)) :
    X.wittClass ∈ unitarizableSubgroup ↔ Nonempty (UnitaryModel (X.localModel h).C) := by
  rw [← X.wittClass_localModel h]
  exact (X.localModel h).wittClass_mem_unitarizable_iff (X.localModel_anisotropic h m)

theorem wittClass_mem_unitarizable_iff_exists_local :
    X.wittClass ∈ unitarizableSubgroup ↔
      ∃ (A : X.C) (_ : MonObj A) (h : IsConnectedEtaleAlgebraObject ℂ A),
        Nonempty (UnitaryModel (X.localModel h).C) := by
  constructor
  · intro p
    obtain ⟨A,i,h,m⟩ := X.exists_maximal
    exact ⟨A,i,h,(X.wittClass_mem_unitarizable_iff_local h m).mp p⟩
  · rintro ⟨A,i,h,p⟩
    rw [← X.wittClass_localModel h]
    exact (X.localModel h).wittClass_mem_unitarizable p

end CatLib.NondegenerateBraidedFusion
