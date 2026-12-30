/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:43:25 +08:00
-/
module

public import CatLib.FusionCategory.SuperWitt.UnitaryCenter
public import CatLib.FusionCategory.Signature.Minimal
public import CatLib.FusionCategory.Witt.UnitaryCondensation

/-! # Testing unitarizability on centers and on minimal representatives

Two questions about pseudo-unitary categories have distinct reductions.
For individual categories it suffices to test Drinfeld centers, or even
super-Witt trivial categories. For the existence of a unitarizable
representative in each pseudo-unitary class, the test objects are instead
the completely anisotropic categories.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory GradedHilbert FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

/-- A reduction of the pseudo-unitarity question to Witt trivial categories.
This is an equivalence of universal statements, with no assumption that
either holds. -/
theorem Witt.unitaryModel_of_pseudoUnitary_iff_centers :
    (∀ (C : Type 1) [Category.{0} C] [FusionCategory ℂ C],
      IsPseudoUnitary C → Nonempty (UnitaryModel C)) ↔
    (∀ X : Witt.Model ℂ, Witt.classOf X = 0 →
      IsPseudoUnitary X.C → Nonempty (UnitaryModel X.C)) := by
  refine ⟨fun h X _ => h X.C, ?_⟩
  intro h C c f p
  let := FusionCategory.center ℂ C
  exact UnitaryModel.of_center (C := C)
    (h (Witt.center ℂ C) (Witt.center_zero ℂ C) ((pseudoUnitary_center_iff C).mpr p))

/-- The relative version only needs the split relative centers obtained
by adjoining super vector spaces to ordinary Drinfeld centers. -/
theorem SuperWitt.unitaryModel_of_pseudoUnitary_iff_centers :
    (∀ (C : Type 1) [Category.{0} C] [FusionCategory ℂ C],
      IsPseudoUnitary C → Nonempty (UnitaryModel C)) ↔
    (∀ X : SuperWitt.Model ℂ, SuperWitt.classOf X = 0 →
      IsPseudoUnitary X.C → Nonempty (UnitaryModel X.C)) := by
  refine ⟨fun h X _ => h X.C, ?_⟩
  intro h
  apply Witt.unitaryModel_of_pseudoUnitary_iff_centers.mpr
  intro X z p
  exact X.tensorSVec_unitaryModel_iff.mp
    (h X.tensorSVec (by rw [← SuperWitt.baseChange_classOf,z,map_zero])
      (X.tensorSVec_pseudoUnitary_iff.mpr p))

/-- Equality of the ordinary subgroups tests exactly the minimal
pseudo-unitary representatives. -/
theorem Witt.unitarizableSubgroup_eq_iff :
    Witt.unitarizableSubgroup = Signature.unitary ↔
    (∀ X : Witt.Model ℂ, IsCompletelyAnisotropic ℂ X.C →
      IsPseudoUnitary X.C → Nonempty (UnitaryModel X.C)) := by
  constructor
  · intro h X a p
    rw [← X.wittClass_mem_unitarizable_iff a,h]
    exact X.wittClass_mem_unitary p
  · intro h
    apply le_antisymm Witt.unitarizableSubgroup_le
    intro x p
    obtain ⟨X,a,rfl⟩ := Witt.exists_anisotropic x
    rw [← NondegenerateBraidedFusion.wittClass_model] at p ⊢
    exact X.wittClass_mem_unitarizable (h X a ((X.wittClass_mem_unitary_iff a).mp p))

theorem SuperWitt.unitarizableSubgroup_eq_iff :
    SuperWitt.unitarizableSubgroup = SuperWitt.pseudoUnitarySubgroup ↔
    (∀ X : SuperWitt.Model ℂ, IsCompletelyAnisotropic ℂ X.C →
      IsPseudoUnitary X.C → Nonempty (UnitaryModel X.C)) := by
  constructor
  · intro h X a
    rw [← SuperWitt.mem_unitarizable_iff X a,h,SuperWitt.mem_pseudoUnitary_iff X a]
    exact id
  · intro h
    apply le_antisymm SuperWitt.unitarizableSubgroup_le
    intro x p
    obtain ⟨X,a,rfl⟩ := SuperWitt.exists_anisotropic x
    exact (SuperWitt.mem_unitarizable_iff X a).mpr
      (h X a ((SuperWitt.mem_pseudoUnitary_iff X a).mp p))

/-- The two anisotropic tests are equivalent. -/
theorem SuperWitt.unitaryModel_of_pseudoUnitary_iff_anisotropic :
    (∀ X : Witt.Model ℂ, IsCompletelyAnisotropic ℂ X.C →
      IsPseudoUnitary X.C → Nonempty (UnitaryModel X.C)) ↔
    (∀ X : SuperWitt.Model ℂ, IsCompletelyAnisotropic ℂ X.C →
      IsPseudoUnitary X.C → Nonempty (UnitaryModel X.C)) := by
  rw [← Witt.unitarizableSubgroup_eq_iff, ← SuperWitt.unitarizableSubgroup_eq_iff]
  constructor
  · exact fun h => congrArg (AddSubgroup.map (SuperWitt.baseChange ℂ)) h
  · intro h
    ext x
    rw [← SuperWitt.baseChange_mem_unitarizable_iff, h, SuperWitt.baseChange_mem_pseudoUnitary_iff]

end CatLib
