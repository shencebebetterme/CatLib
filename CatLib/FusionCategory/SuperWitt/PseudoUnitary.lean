/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:25:36 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.PseudoUnitary
public import CatLib.FusionCategory.Signature.Product
public import CatLib.FusionCategory.Signature.Minimal
public import CatLib.FusionCategory.SuperWitt.Representatives
public import CatLib.FusionCategory.Fermionic.Kernel

/-! # Pseudo-unitary super-Witt representatives

Minimal modular extensions and extension by super vector spaces are both
index-two constructions. Pseudo-unitarity therefore passes in both directions.
The pseudo-unitary super-Witt classes are the image of the corresponding
ordinary subgroup, and the full inverse image recovers that subgroup.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory CondensableAlgebraClass TensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 4096

namespace SuperWitt

def pseudoUnitarySubgroup : AddSubgroup (SuperWittGroup ℂ) :=
  Signature.unitary.map (baseChange ℂ)

theorem mem_pseudoUnitarySubgroup_iff {x : SuperWittGroup ℂ} :
    x ∈ pseudoUnitarySubgroup ↔
      ∃ B : Model ℂ, classOf B = x ∧ IsPseudoUnitary B.C :=
  mem_map_iff_representative Signature.unitary
    (fun X => IsPseudoUnitary X.C) (fun B => IsPseudoUnitary B.C)
    (fun _ => Iff.rfl) (fun X => X.tensorSVec_pseudoUnitary_iff.mpr)
    (fun _ _ e => e.pseudoUnitary_iff.mpr)

theorem baseChange_mem_pseudoUnitary_iff {x : WittGroup ℂ} :
    baseChange ℂ x ∈ pseudoUnitarySubgroup ↔ x ∈ Signature.unitary := by
  refine ⟨fun h => ?_,fun u => ⟨x,u,rfl⟩⟩
  obtain ⟨B,e,p⟩ := mem_pseudoUnitarySubgroup_iff.mp h
  obtain ⟨X,t,r⟩ := (baseChange_eq_classOf_iff B x).mp e.symm
  exact ⟨X,r,t.pseudoUnitary_iff.mpr p⟩

variable (X : Model ℂ) {A : X.C} [MonObj A] (h : IsConnectedEtaleAlgebraObject ℂ A)

theorem condense_pseudoUnitary_iff :
    letI := h.1.1
    letI := LocalModules.braidedFusion ℂ A h
    letI := (LocalModules.braidedFusion ℂ A h).rigid
    IsPseudoUnitary (X.condense A h).C ↔ IsPseudoUnitary (LocalModules A) := by
  let := h.1.1
  let := LocalModules.braidedFusion ℂ A h
  let := (LocalModules.braidedFusion ℂ A h).rigid
  exact ((isBraidedEquivalent_iff_nonempty ℂ _ _).mpr
    ⟨localEquivalence X A h⟩).isTensorEquivalent.pseudoUnitary_iff.symm

theorem mem_pseudoUnitary_iff (a : IsCompletelyAnisotropic ℂ X.C) :
    classOf X ∈ pseudoUnitarySubgroup ↔ IsPseudoUnitary X.C := by
  rw [mem_pseudoUnitarySubgroup_iff]
  apply representative_iff_minimal X a (fun Y => IsPseudoUnitary Y.C)
  · exact fun _ _ E =>
      ((isBraidedEquivalent_iff_nonempty ℂ _ _).mpr ⟨E⟩).isTensorEquivalent.pseudoUnitary_iff.mp
  · exact fun Y p D _ g _ => (condense_pseudoUnitary_iff Y g).mpr
      (LocalModules.pseudoUnitary D g p)

/-- A single maximal condensation tests the entire super-Witt class. -/
theorem mem_pseudoUnitary_iff_local (m : IsMax (of h)) :
    letI := h.1.1
    letI := LocalModules.braidedFusion ℂ A h
    letI := (LocalModules.braidedFusion ℂ A h).rigid
    classOf X ∈ pseudoUnitarySubgroup ↔ IsPseudoUnitary (LocalModules A) := by
  rw [condensation X A h, mem_pseudoUnitary_iff _ ((condense_anisotropic_iff X h).mpr m)]
  exact condense_pseudoUnitary_iff X h

end SuperWitt
end CatLib
