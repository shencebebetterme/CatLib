/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, TensorCat/ModularLift/Proofs.lean.
-/
module

public import CatLib.Modular.Group.CentralCover.Main
public import CatLib.Modular.Group.LinearLift
public import CatLib.Modular.Data.ProjectiveRep

/-! # Exact linear level from a projective congruence kernel

A projective representation with the expected congruence level forces the
kernel of every lift to contain the principal subgroup at its own translation
order. No choices of scalars, roots of unity or generators of the range are
needed in the criterion.
-/

public section
open Matrix CongruenceSubgroup
open scoped MatrixGroups
namespace ModularGroup

variable {ι k : Type*} [Fintype ι] [DecidableEq ι] [Field k]
    (ρ : SL(2, ℤ) →* GL ι k) {φ : SL(2, ℤ) →* ProjGenLinGroup ι k}
    (lift : ProjGenLinGroup.mk.comp ρ = φ)

include lift

/-- A lift is scalar on the entire projective kernel. -/
theorem scalar_of_mem_projective_ker {g : SL(2, ℤ)} (hg : g ∈ φ.ker) :
    ∃ a : kˣ, ρ g = GeneralLinearGroup.scalar ι a := by
  rw [← lift] at hg
  change ProjGenLinGroup.mk (ρ g) = 1 at hg
  rw [ProjGenLinGroup.mk_eq_one, GeneralLinearGroup.center_eq_range_scalar] at hg
  exact hg.imp (fun _ eq => eq.symm)

theorem projective_order_dvd_order : orderOf (φ T) ∣ orderOf (ρ T) := by
  rw [← lift]
  exact orderOf_map_dvd ProjGenLinGroup.mk _

/-- Finite image of any linear lift, without a bound on its level. -/
theorem finite_range_of_projective_congruence {N : ℕ} (hN : N ≠ 0) (h : Gamma N ≤ φ.ker) :
    Finite ρ.range := by
  apply finite_range_of_forall_mem_Gamma_eq_smul_one ρ hN
  intro γ hγ
  apply ModularData.exists_coe_eq_smul_one_of_mk_eq_one
  rw [← lift] at h
  exact h hγ

/-- The translation order detects all principal congruence subgroups
in the kernel of a lift. This also covers level zero. -/
theorem gamma_le_ker_iff_of_projective_congruence
    (hN : orderOf (φ T) ≠ 0) (h : Gamma (orderOf (φ T)) ≤ φ.ker) (m : ℕ) :
    Gamma m ≤ ρ.ker ↔ orderOf (ρ T) ∣ m := by
  refine ⟨orderOf_map_T_dvd_of_Gamma_le_ker ρ, fun hm => ?_⟩
  have := finite_range_of_projective_congruence ρ lift hN h
  have hn : 0 < orderOf (ρ T) :=
    Nat.pos_of_dvd_of_pos (orderOf_map_dvd ρ.range.subtype (ρ.rangeRestrict T)) (orderOf_pos _)
  apply (CatLib.CongruenceProjection.gamma_le_of_dvd hm).trans
  apply Gamma_le_ker_of_commute ρ hn.ne' (pow_orderOf_eq_one _)
  intro γ hγ g
  have le := CatLib.CongruenceProjection.gamma_le_of_dvd (projective_order_dvd_order ρ lift)
  obtain ⟨x, hx⟩ := scalar_of_mem_projective_ker ρ lift (h (le hγ))
  rw [hx]
  exact scalar_commute x _

end ModularGroup
