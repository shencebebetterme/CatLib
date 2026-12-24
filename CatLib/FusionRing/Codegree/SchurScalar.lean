/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 14:54:30 +08:00
-/
module

public import CatLib.FusionRing.Codegree.Field
public import CatLib.FusionRing.FiniteAction

/-! # The scalar definition of formal codegree over the coefficient field

Cyclicity of the based-ring coefficients and of the character imply
centrality of the character-weighted sum. On a simple module it acts by
a scalar, which is the trace formula. Finite dimension follows from
irreducibility and the existence of the finite integral basis.
-/

@[expose] public section
noncomputable section
namespace CatLib.Codegree
open Module
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
variable {I A : Type*} [Fintype I] [Ring A] (B : BasedRingData I A)
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (ρ : A →+* End F V)
local notation "R" => fun i => ρ (B.basis i)
local notation "χ" => fun i => LinearMap.trace F V (ρ (B.basis (B.dual i)))

private theorem expand (i j : I) :
    (R) i * (R) j = ∑ l, (B.coeff i j l : F) • (R) l := by
  rw [← map_mul]
  conv_lhs => rw [← B.basis.sum_repr (B.basis i * B.basis j), map_sum]
  simp only [map_zsmul, PositiveBasis.coeff, Int.cast_smul_eq_zsmul]

private theorem trace_expand (i j : I) :
    LinearMap.trace F V ((R) i * (R) j) = ∑ l, (B.coeff i j (B.dual l) : F) * (χ) l := by
  rw [expand, map_sum, ← Equiv.sum_comp B.dual]
  simp only [map_smul, smul_eq_mul]

/-- The character-weighted sum commutes with every basis operator. -/
theorem schur_commutes (i : I) :
    (∑ j, (χ) j • (R) j) * (R) i = (R) i * ∑ j, (χ) j • (R) j := by
  rw [Finset.sum_mul, Finset.mul_sum]
  simp only [smul_mul_assoc, mul_smul_comm, expand, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  rw [← Finset.sum_smul, ← Finset.sum_smul]
  apply congrArg (fun a : F => a • (R) l)
  have r (j : I) : B.coeff j i l = B.coeff i (B.dual l) (B.dual j) := by
    simpa only [B.dual_involutive l] using B.coeff_cyclic j i (B.dual l)
  have s (j : I) : B.coeff i j l = B.coeff (B.dual l) i (B.dual j) := by
    simpa only [B.dual_involutive l] using (B.coeff_cyclic (B.dual l) i j).symm
  simp_rw [r, s, mul_comm ((χ) _)]
  rw [← trace_expand, ← trace_expand, LinearMap.trace_mul_comm]

variable [Nontrivial V] (irr : ∀ U : Submodule F V,
    (∀ i, ∀ v ∈ U, ρ (B.basis i) v ∈ U) → U = ⊥ ∨ U = ⊤)
include irr

theorem finite_of_simple : FiniteDimensional F V :=
  ActionSpan.finite_of_integral_basis B.basis ρ fun U h => irr U fun i => h (B.basis i)

/-- The Schur element acts on the given simple module by its formal
codegree, including over noncomplex coefficient fields. -/
theorem schur_action_over [CharZero F] [IsAlgClosed F] :
    ∑ j, (χ) j • (R) j = formalOver B ρ • 1 := by
  have := finite_of_simple B ρ irr
  let z := ∑ j, (χ) j • (R) j
  obtain ⟨c,hc⟩ := z.exists_eigenvalue
  have top : z.eigenspace c = ⊤ := by
    refine (irr _ ?_).resolve_left hc
    intro i v hv
    rw [End.mem_eigenspace_iff, ← End.mul_apply, show z * (R) i = (R) i * z from
      schur_commutes B ρ i, End.mul_apply, End.mem_eigenspace_iff.mp hv, map_smul]
  have eq : z = c • 1 := LinearMap.ext fun v => End.mem_eigenspace_iff.mp (top.ge Submodule.mem_top)
  have tr := congrArg (LinearMap.trace F V) eq
  simp only [z, map_sum, map_smul, smul_eq_mul, LinearMap.trace_one] at tr
  have val : formalOver B ρ = c :=
    (div_eq_iff (Nat.cast_ne_zero.mpr finrank_pos.ne')).mpr tr
  rw [val]
  exact eq

end CatLib.Codegree
