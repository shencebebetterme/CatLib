/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:56:58 +08:00
-/
module

public import CatLib.FusionCategory.MaximalCondensation
public import CatLib.FusionCategory.Symmetric.FullCondensation
public import CatLib.FusionCategory.SuperWitt.Simple.Piece
public import CatLib.FusionCategory.SuperWitt.DimensionTwo

/-! # The size of a maximal symmetric condensation

After any maximal connected étale condensation, a symmetric fusion
category has dimension one or two. The two possibilities are detected
by the existence of an ordinary symmetric fiber functor before condensation.
In the fermionic case every maximal algebra has half the original dimension.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type*} [Category* C] [FusionCategory k C] [SymmetricCategory C]

/-- An anisotropic Tannakian category has only the tensor unit as a simple. -/
theorem IsCompletelyAnisotropic.dim_one_of_tannakian (h : IsCompletelyAnisotropic k C)
    (t : IsTannakian k C) : fusionGlobalFPDim (C := C) k = 1 := by
  obtain ⟨A, m, et, dim⟩ := (isTannakian_iff_full_condensation k).mp t
  obtain ⟨e⟩ := h A et
  exact dim.symm.trans ((fusionFPDim_iso k ((Mon.forget _).mapIso e.symm)).trans
    (fusionFPDim_unit k))

/-- A fermionic anisotropic symmetric fusion category has dimension two. -/
theorem IsCompletelyAnisotropic.dim_two_of_not_tannakian (h : IsCompletelyAnisotropic k C)
    (nt : ¬ IsTannakian k C) : fusionGlobalFPDim (C := C) k = 2 := by
  apply le_antisymm
  · by_contra! big
    let := BraidedFusionCategory.ofExisting k C
    obtain ⟨D, _, _, t, gt, ⟨j⟩⟩ := exists_nontrivial_tannakian_of_symmetric_over k big
    exact gt.ne ((SuperWitt.anisotropic_of_embedding j h).dim_one_of_tannakian t).symm
  · let := SimpleClass.fintype k C
    have diff : ∃ i : SimpleClass C, i ≠ fusionUnitClass k := by
      by_contra! all
      exact nt (isTannakian_of_odd_fpDim_over k
        (show fusionGlobalFPDim (C := C) k = (1 : ℕ) by
          rw [Nat.cast_one, fusionGlobalFPDim_eq_one_iff_unitClass]
          exact all) odd_one)
    obtain ⟨i, hi⟩ := diff
    have : Nontrivial (SimpleClass C) := ⟨i, _, hi⟩
    have two : 2 ≤ Fintype.card (SimpleClass C) := Fintype.one_lt_card_iff_nontrivial.mpr this
    exact le_trans (by exact_mod_cast two) (rank_le_globalFPDim k)

namespace LocalModules

/-- The residual sector sees exactly the same obstruction to an ordinary
fiber functor as the original symmetric category. -/
theorem tannakian_iff (A : C) [MonObj A] (et : IsConnectedEtaleAlgebraObject k A) :
    letI := et.1.1
    letI := braidedFusion k A et
    IsTannakian k (LocalModules A) ↔ IsTannakian k C := by
  let := et.1.1
  let := braidedFusion k A et
  let := (braidedFusion k A et).rigid
  exact ⟨IsTannakian.of_localModules k A et, fun t =>
    ((isTannakian_iff_positive_over.mp t).localModules A et).isTannakian⟩

/-- Every maximal condensable algebra has the same dimension. -/
theorem maximal_dimension (A : C) [MonObj A] (et : IsConnectedEtaleAlgebraObject k A)
    (maximal : IsMax (CondensableAlgebraClass.of et)) :
    (IsTannakian k C → fusionGlobalFPDim (C := C) k = fusionFPDim k A) ∧
    (¬ IsTannakian k C → fusionGlobalFPDim (C := C) k = 2 * fusionFPDim k A) := by
  let := et.1.1
  let := braidedFusion k A et
  let := (braidedFusion k A et).rigid
  have an := (anisotropic_iff_maximal k A et).mpr maximal
  have eq := (eq_div_iff (fusionFPDim_pos_of_nonzero k A et.not_isZero).ne').mp
    (globalFPDim_of_symmetric k A et)
  constructor
  · intro t
    rwa [an.dim_one_of_tannakian ((tannakian_iff A et).mpr t), one_mul, eq_comm] at eq
  · intro nt
    rwa [an.dim_two_of_not_tannakian (mt (tannakian_iff A et).mp nt), eq_comm] at eq

end LocalModules
end CatLib
