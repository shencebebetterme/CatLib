/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, R1607.
-/
module

public import CatLib.FusionCategory.Symmetric.DeligneConsequences
public import CatLib.TensorCategory.ExactSequence.Trivial

/-! # Full condensation of a symmetric fusion category

A connected étale algebra has the full Frobenius–Perron dimension of the
symmetric category precisely when its module category has rank one. Such
an algebra exists exactly in the Tannakian case.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]

/-- Full dimension of the algebra is equivalent to a unique simple module. -/
theorem IsConnectedEtaleAlgebraObject.full_iff_unique_simple [BraidedCategory C]
    (A : C) [MonObj A] (et : IsConnectedEtaleAlgebraObject k A) :
    fusionFPDim k A = fusionGlobalFPDim (C := C) k ↔ Subsingleton (SimpleClass (RightModules A)) := by
  let := et.1.1
  let := RightModules.rigid k A et.1.2
  let := RightModules.fusion k A et
  have pos := fusionFPDim_pos_of_nonzero k A et.not_isZero
  rw [eq_comm, ← div_eq_one_iff_eq pos.ne', ← RightModules.globalFPDim k A et,
    fusionGlobalFPDim_eq_one_iff_unitClass]
  exact ⟨fun h => ⟨fun i j => (h i).trans (h j).symm⟩, fun h i => h.elim _ _⟩

variable [SymmetricCategory C]

/-- It suffices to trivialize free modules, since separability makes all
modules retracts of free ones. -/
theorem TrivializesByFreeModules.full (A : C) [MonObj A] (et : IsConnectedEtaleAlgebraObject k A)
    (h : TrivializesByFreeModules k A et) : fusionFPDim k A = fusionGlobalFPDim (C := C) k := by
  let := et.1.1
  let := RightModules.rigid k A et.1.2
  let := RightModules.fusion k A et
  rw [eq_comm, ← div_eq_one_iff_eq (fusionFPDim_pos_of_nonzero k A et.not_isZero).ne',
    ← RightModules.globalFPDim k A et, fusionGlobalFPDim_eq_one_iff_sumOfTensorUnits]
  intro M
  obtain ⟨r⟩ := RightModules.nonempty_freeRetract et.1.2 M
  obtain ⟨n, -, e⟩ := h M.A
  exact IsSumOfTensorUnits.subobject k ⟨n, e⟩ r.i

/-- A full-dimensional condensable algebra exists exactly in the absence
of a fermionic parity obstruction. -/
theorem isTannakian_iff_full_condensation [CharZero k] :
    IsTannakian k C ↔ ∃ (A : C) (_ : MonObj A), IsConnectedEtaleAlgebraObject k A ∧
      fusionFPDim k A = fusionGlobalFPDim (C := C) k := by
  constructor
  · intro tan
    obtain ⟨A, alg, et, free⟩ := tan.exists_trivializingAlgebra k
    exact ⟨A, alg, et, free.full k A et⟩
  · rintro ⟨A, alg, et, dim⟩
    let := et.1.1
    let := LocalModules.braidedFusion k A et
    let := (LocalModules.braidedFusion k A et).rigid
    have one : fusionGlobalFPDim (C := LocalModules A) k = (1 : ℕ) := by
      rw [LocalModules.globalFPDim_of_symmetric k A et, ← dim, Nat.cast_one,
        div_self (fusionFPDim_pos_of_nonzero k A et.not_isZero).ne']
    exact IsTannakian.of_localModules k A et
      (isTannakian_of_odd_fpDim_over k one odd_one)

end CatLib
