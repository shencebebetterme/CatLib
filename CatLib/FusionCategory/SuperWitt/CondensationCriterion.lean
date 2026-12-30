/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 10:16:06 +08:00
-/
module

public import CatLib.FusionCategory.SuperWitt.LocalModules
public import CatLib.FusionCategory.SuperWitt.Uniqueness
public import CatLib.FusionCategory.MaximalCondensation
public import CatLib.FusionCategory.EtaleTransport

/-! # Comparing super-Witt classes by a single condensation

Choose any maximal connected étale algebra in each input. The corresponding
categories of local modules are linearly braided equivalent exactly when
the input classes agree. Maximality of the algebra is equivalent to
maximality of its dimension, and complete anisotropy of the representative
is equivalent to minimality of its dimension in the class.
-/

@[expose] public section
noncomputable section
namespace CatLib.SuperWitt
open CategoryTheory MonoidalCategory CondensableAlgebraClass
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 220000
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    (X Y : Model k)
    {A : X.C} [MonObj A] {B : Y.C} [MonObj B]
    (ha : IsConnectedEtaleAlgebraObject k A) (hb : IsConnectedEtaleAlgebraObject k B)

/-- Every maximal algebra yields the anisotropic super-Witt representative. -/
theorem condense_anisotropic_iff :
    IsCompletelyAnisotropic k (X.condense A ha).C ↔ IsMax (of ha) := by
  let := ha.1.1
  let := LocalModules.braidedFusion k A ha
  let := (LocalModules.braidedFusion k A ha).rigid
  exact (localEquivalence X A ha).completelyAnisotropic_iff.symm.trans
    (LocalModules.anisotropic_iff_maximal k A ha)

/-- Super-Witt comparison on the actual local module categories. -/
theorem class_eq_iff_local (ma : IsMax (of ha)) (mb : IsMax (of hb)) :
    letI := ha.1.1
    letI := hb.1.1
    classOf X = classOf Y ↔ Nonempty (LinearBraidedEquivalence k (LocalModules A) (LocalModules B)) := by
  let := ha.1.1
  let := hb.1.1
  let E := localEquivalence X A ha
  let F := localEquivalence Y B hb
  rw [condensation X A ha, condensation Y B hb,
    class_eq_iff_braided ((condense_anisotropic_iff X ha).mpr ma)
      ((condense_anisotropic_iff Y hb).mpr mb),
    TensorCategory.isBraidedEquivalent_iff_nonempty]
  exact ⟨fun t => ⟨E.trans (t.some.trans F.symm)⟩, fun t => ⟨E.symm.trans (t.some.trans F)⟩⟩

/-- Completely anisotropic categories are precisely the representatives of
least Frobenius–Perron dimension in their super-Witt class. -/
theorem anisotropic_iff_minimal_dimension :
    IsCompletelyAnisotropic k X.C ↔
      ∀ Y : Model k, classOf X = classOf Y →
        fusionGlobalFPDim (C := X.C) k ≤ fusionGlobalFPDim (C := Y.C) k := by
  constructor
  · intro a Y e
    obtain ⟨V,m,h,t⟩ := CondensableAlgebraClass.exists_maximal k Y.C
    obtain ⟨E⟩ := anisotropic_unique (e.trans (condensation Y V h)) a
      ((condense_anisotropic_iff Y h).mpr t)
    rw [fusionGlobalFPDim_equivalence k E.equiv, condensation_dim]
    exact div_le_self (zero_le_one.trans (one_le_fusionGlobalFPDim k Y.C))
      (one_le_pow₀ (one_le_fusionFPDim_of_nonzero k V h.not_isZero))
  · intro minimal V m h
    by_contra n
    exact (height_drop X V h n).not_ge (Nat.floor_mono (minimal _ (condensation X V h)))

theorem isMax_iff_largest_dimension :
    IsMax (of ha) ↔ ∀ (D : X.C) [MonObj D], IsConnectedEtaleAlgebraObject k D →
      fusionFPDim k D ≤ fusionFPDim k A := by
  refine ⟨fun m D _ hd => ?_, isMax_of_largest_dimension ha⟩
  have a := (condense_anisotropic_iff X ha).mpr m
  have le := (anisotropic_iff_minimal_dimension _).mp a _
    ((condensation X A ha).symm.trans (condensation X D hd))
  have pos := zero_lt_one.trans_le (one_le_fusionGlobalFPDim k X.C)
  have pa := fusionFPDim_pos_of_nonzero k A ha.not_isZero
  have pd := fusionFPDim_pos_of_nonzero k D hd.not_isZero
  rw [condensation_dim, condensation_dim,
    div_le_div_iff₀ (sq_pos_of_pos pa) (sq_pos_of_pos pd)] at le
  exact (sq_le_sq₀ pd.le pa.le).mp (le_of_mul_le_mul_left le pos)

end CatLib.SuperWitt
