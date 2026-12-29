/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:45:50 +08:00
-/
module

public import CatLib.FusionCategory.Codegree.TraceCongruence

/-! # Testing linear identities on an entire codegree eigenspace

When characters of a prescribed formal codegree satisfy a common
linear equation, any eigenvector of the Casimir with that eigenvalue
satisfies its homogeneous extension. This permits integral tests even
when the individual character entries are irrational.
-/

@[expose] public section
noncomputable section
namespace CatLib.Codegree
open CategoryTheory Matrix FusionCenter CharacterProjector
set_option backward.isDefEq.respectTransparency false

private theorem transfer {n : ℕ} {K U : Matrix (Fin n) (Fin n) ℂ} {d : Fin n → ℂ}
    (hu : IsUnit U) (basis : K * U = U * diagonal d) {v x : Fin n → ℂ} {z : ℂ}
    (eig : K *ᵥ x = z • x) (test : ∀ j, d j = z → (v ᵥ* U) j = 0) :
    v ⬝ᵥ x = 0 := by
  obtain ⟨a,rfl⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hu x
  have diag : diagonal d *ᵥ a = z • a := by
    apply Matrix.mulVec_injective_of_isUnit hu
    rw [Matrix.mulVec_mulVec,← basis,← Matrix.mulVec_mulVec,eig,Matrix.mulVec_smul]
  rw [Matrix.dotProduct_mulVec]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases eq : a j = 0
  · exact mul_eq_zero_of_right _ eq
  · have f := congrFun diag j
    rw [Matrix.mulVec_diagonal,Pi.smul_apply,smul_eq_mul] at f
    exact mul_eq_zero_of_left (test j (mul_right_cancel₀ eq f)) _

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)] {n : ℕ}

theorem test_eigenvector
    (comm : ∀ x y : GrothendieckRing C, Commute x y)
    (e : Fin n ≃ SimpleClass C) (v : Fin n → ℂ) {f : ℕ}
    (test : ∀ χ : GrothendieckRing C →+* ℂ, dualCodegree χ = f →
      ∑ i, v i * χ (GrothendieckRing.of (e i).rep) = 0)
    (x : Fin n → ℤ) (eig : (categoryTable ℂ e).codegreeMatrix *ᵥ x = (f : ℤ) • x) :
    ∑ i, v i * (x i : ℂ) = 0 := by
  obtain ⟨ψ,hu,basis⟩ := table_basis comm e
  refine transfer hu basis (v := v) (x := (Int.castRingHom ℂ) ∘ x) (z := f)
    ?_ (fun j => test (ψ j))
  funext i
  rw [← RingHom.map_mulVec,eig,Pi.smul_apply,smul_eq_mul,Pi.smul_apply,smul_eq_mul,map_mul]
  simp

end CatLib.Codegree
