/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 18:32:44 +08:00
-/
module

public import CatLib.FusionRing.Analysis.VectorStates

/-! # Matrix-coefficient inequalities in every arity

For a based ring with dual Schur positivity, diagonal coefficients of
unital star representations satisfy the inequalities of Etingof, Nikshych
and Ostrik, Theorem 4.1(i). No irreducibility is required.
-/

@[expose] public section
noncomputable section
namespace CatLib.BasedRingData
open scoped InnerProductSpace TensorProduct ComplexOrder
set_option backward.isDefEq.respectTransparency false
variable {I A : Type*} [Fintype I] [Ring A] (B : BasedRingData I A)

section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- A unital representation respects star when dual simple labels act by adjoints. -/
def IsStarRepresentation (ρ : A →+* Module.End ℂ V) : Prop :=
  ∀ i u v, ⟪u,ρ (B.basis (B.dual i)) v⟫_ℂ = ⟪ρ (B.basis i) u,v⟫_ℂ

theorem coefficient_positiveRow {ρ : A →+* Module.End ℂ V} (h : B.IsStarRepresentation ρ)
    (v : V) : B.PositiveRow (fun i => ⟪ρ (B.basis i) v,v⟫_ℂ) := by
  let R := AlgHom.liftEquiv ℤ ℂ A (Module.End ℂ V) ρ.toIntAlgHom
  let q : V → V →ₗ[ℂ] ℂ := innerₛₗ ℂ
  have val (i : I) : R ((B.basis.baseChange ℂ) i) = ρ (B.basis i) := by
    rw [Module.Basis.baseChange_apply,AlgHom.liftEquiv_tmul,one_smul]
    rfl
  have symm (u w : V) : star (q u w) = q w u := inner_conj_symm w u
  have pos (u : V) : 0 ≤ q u u := by
    change 0 ≤ ⟪u,u⟫_ℂ
    rw [inner_self_eq_norm_sq_to_K]
    change 0 ≤ (‖u‖ : ℂ) ^ 2
    rw [← Complex.ofReal_pow]
    exact Complex.zero_le_real.mpr (sq_nonneg _)
  have adj (i : I) (u w : V) : q u (R ((B.basis.baseChange ℂ) (B.dual i)) w) =
      q (R ((B.basis.baseChange ℂ) i) u) w := by
    rw [val,val]; exact h i _ _
  convert B.vector_positiveRow R q symm pos adj v using 1
  funext i
  rw [val]
  exact (h i v v).symm

end

variable {u : B.IsUnital} {J : Type*} [Fintype J]
  {V : J → Type*} [∀ j, NormedAddCommGroup (V j)] [∀ j, InnerProductSpace ℂ (V j)]
  (ρ : ∀ j, A →+* Module.End ℂ (V j)) (hρ : ∀ j, B.IsStarRepresentation (ρ j))
local notation "d" => (fun i => (B.fpDim (B.basis i) : ℂ))

include hρ in
theorem matrix_moment_nonneg (h : B.HasDualSchur u) (v : ∀ j, V j) :
    0 ≤ ∑ i, d i ^ 2 * ∏ j, ⟪ρ j (B.basis i) (v j),v j⟫_ℂ / d i :=
  B.row_moment_nonneg h _ fun j => B.coefficient_positiveRow (hρ j) (v j)

include hρ in
/-- Same inequality with the coefficient written as `v* ρ(x) v`. -/
theorem column_moment_nonneg (h : B.HasDualSchur u) (v : ∀ j, V j) :
    0 ≤ ∑ i, d i ^ 2 * ∏ j, ⟪v j,ρ j (B.basis i) (v j)⟫_ℂ / d i := by
  rw [← Equiv.sum_comp B.dual]
  simpa only [fpDim_dual,show ∀ i j,
    ⟪v j,ρ j (B.basis (B.dual i)) (v j)⟫_ℂ = ⟪ρ j (B.basis i) (v j),v j⟫_ℂ from
    fun i j => hρ j i _ _] using B.matrix_moment_nonneg ρ hρ h v

end CatLib.BasedRingData
