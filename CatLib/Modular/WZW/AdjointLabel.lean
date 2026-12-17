/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:22:48 +08:00
-/
module

public import CatLib.Modular.WZW.CharacterOrbit

/-! # The adjoint label

The highest long root, in Dynkin coordinates, has level two. The
weight-lattice element representing it in the basic form is the
coroot of the highest root.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open RootPairing
set_option backward.isDefEq.respectTransparency false
variable (t : DynkinType)
local notation "I" => Fin t.rank
local notation "P" => t.rootPairing ℝ

/-- Dynkin labels of the highest long root. -/
def adjointLabel (i : I) : ℕ := t.corootScale i * (t.comarkPairing i).toNat

theorem adjointLabel_cast (i : I) :
    (t.adjointLabel i : ℤ) = (t.corootScale i : ℤ) * t.comarkPairing i := by
  rw [adjointLabel, Nat.cast_mul, Int.toNat_of_nonneg (t.comarkPairing_nonneg i)]

theorem level_adjointLabel : t.level t.adjointLabel = 2 := by
  apply Nat.cast_injective (R := ℤ)
  rw [level, Nat.cast_sum]
  simp only [Nat.cast_mul, adjointLabel_cast, ← mul_assoc]
  exact t.comark_norm

def adjointPoint : t.levelForm.lattice :=
  ⟨(P).coroot t.highestIndex,t.levelForm.integral (Submodule.subset_span (Set.mem_range_self _))⟩

theorem adjointPoint_coord (i : I) :
    t.dynkinCoordinates t.adjointPoint i = (t.adjointLabel i : ℤ) := by
  apply Int.cast_injective (α := ℝ)
  rw [t.dynkinCoordinates_apply, t.levelForm.symmetric.eq]
  change t.levelForm.form (Pi.single i 1) ((P).coroot (t.base ℝ).highestRoot) = _
  rw [t.coroot_highestRoot, pi_eq_sum_univ' (fun j => (t.comark j : ℝ)), map_sum,
    adjointLabel_cast, Int.cast_mul, comarkPairing, Int.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul, t.levelForm_entry, Int.cast_mul, Int.cast_natCast,
    Int.cast_natCast]
  ring

theorem adjointPoint_level :
    (P).root' t.highestIndex t.adjointPoint = 2 := by
  change (P).root' t.highestIndex ((P).coroot t.highestIndex) = 2
  rw [root'_coroot_eq_pairing, pairing_same]

theorem adjointLabel_E₈ : E₈.adjointLabel = Pi.single 7 1 := by
  funext i
  revert i
  decide +kernel

theorem adjointLabel_E₇ : E₇.adjointLabel = Pi.single 0 1 := by
  funext i
  revert i
  decide +kernel

theorem adjointLabel_E₆ : E₆.adjointLabel = Pi.single 1 1 := by
  funext i
  revert i
  decide +kernel

theorem adjointLabel_F₄ : F₄.adjointLabel = Pi.single 0 1 := by
  funext i
  revert i
  decide +kernel

theorem adjointLabel_G₂ : G₂.adjointLabel = Pi.single 0 1 := by
  funext i
  revert i
  decide +kernel

end CatLib.WZW.DynkinType
