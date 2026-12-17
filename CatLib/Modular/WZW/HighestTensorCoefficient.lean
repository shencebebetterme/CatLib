/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 20:06:46 +08:00
-/
module

public import CatLib.Modular.WZW.LevelBound

/-! # A leading coefficient of a highest tensor

Expand a highest tensor in a homogeneous basis on the right. A nonzero
coefficient with right degree of minimal height is killed by every raising
divided power on the left. This works at the specialized parameter.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.DynkinType
open CategoryTheory Module QuantumGroup QuantumGroup.Lusztig WeightModule
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {t : DynkinType} {k : ℕ} (X Y : t.WeightModules k)
local notation "I" => Fin t.rank
local notation "D" => t.quantumDatum k
local notation "T" => WeightModule.tensor X Y

/-- Coordinates on the right tensor factor with values in the left factor. -/
def rightCoeff : (T).obj.V ≃ₗ[ℂ] Y.Index →₀ X.obj.V :=
  TensorProduct.equivFinsuppOfBasisRight Y.p.basis

theorem rightCoeff_tmul (x : X.obj.V) (y : Y.obj.V) (j : Y.Index) :
    rightCoeff X Y (x ⊗ₜ[ℂ] y) j = Y.p.basis.repr y j • x :=
  TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply Y.p.basis x y j

theorem rightCoeff_proj (v : (T).obj.V) (j : Y.Index) (d : I → ℤ) :
    rightCoeff X Y ((T).p.proj d v) j =
      X.p.proj (d - Y.p.degree j) (rightCoeff X Y v j) := by
  let f := (Finsupp.lapply j).comp (rightCoeff X Y).toLinearMap
  suffices f ∘ₗ (T).p.proj d = (X.p.proj (d - Y.p.degree j)) ∘ₗ f from
    LinearMap.congr_fun this v
  apply (T).p.basis.ext
  rintro ⟨i,l⟩
  change rightCoeff X Y ((T).p.proj d ((T).p.basis (i,l))) j =
    X.p.proj _ (rightCoeff X Y ((T).p.basis (i,l)) j)
  rw [WeightBasis.proj_basis]
  erw [Basis.tensorProduct_apply X.p.basis Y.p.basis i l]
  rw [show (T).p.degree (i,l) = X.p.degree i + Y.p.degree l from rfl]
  by_cases h : l = j
  · subst l
    split <;> rename_i he <;> simp [rightCoeff_tmul, eq_sub_iff_add_eq, he]
  · split <;> simp [rightCoeff_tmul, Ne.symm h]

private theorem coeff_raise (i : I) (n : ℕ) (x : X.obj.V) (l j : Y.Index)
    (hl : t.height (Y.p.degree j) ≤ t.height (Y.p.degree l)) :
    rightCoeff X Y ((T).obj.ρ (dp (D) .pos i n) (x ⊗ₜ[ℂ] Y.p.basis l)) j =
      if l = j then weight ((D).param i) (Y.p.degree j i) ^ n • X.obj.ρ (dp (D) .pos i n) x
      else 0 := by
  change rightCoeff X Y ((FiniteModuleRep.tensor X.obj Y.obj).ρ _ _) j = _
  rw [FiniteModuleRep.tensor_ρ_apply_tmul]
  change rightCoeff X Y (TensorProduct.map _ _ (specializedCoproduct (D) (dp (D) .pos i n))) j = _
  rw [coproduct_pos, map_sum, map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single (n,0)]
  · rw [map_smul, TensorProduct.map_tmul, map_smul, Finsupp.smul_apply, rightCoeff_tmul,
      FiniteModuleRep.eval_apply, FiniteModuleRep.eval_apply, dp_zero, mul_one,
      eigen_pow _ (Y.p.toral l i), map_smul, Finsupp.smul_apply, Basis.repr_self]
    by_cases e : l = j
    · subst l
      simp
    · simp [e, Ne.symm e]
  · rintro ⟨r,s⟩ hrs hne
    have eq : r + s = n := Finset.mem_antidiagonal.mp hrs
    have hs : 0 < s := Nat.pos_of_ne_zero fun e => hne (Prod.ext (by simpa [e] using eq) e)
    have hy : Y.p.basis.repr (Y.obj.ρ (dp (D) .pos i s) (Y.p.basis l)) j = 0 := by
      by_contra hn
      have he : displacement (D) .pos i s = -(displacement (D) .neg i s) := by
        ext u
        simp [displacement]
      rw [Y.p.shift .pos i s l j hn, he, map_add, map_neg] at hl
      have := t.height_lower k i s hs
      omega
    rw [map_smul, TensorProduct.map_tmul, map_smul, Finsupp.smul_apply, rightCoeff_tmul,
      FiniteModuleRep.eval_apply, map_mul, Module.End.mul_apply,
      eigen_pow _ (hasWeight_dp (D) (Y.p.toral l) .pos i s i), map_smul, Finsupp.smul_apply, hy,
      smul_zero, zero_smul, smul_zero]
  · simp

variable {X Y}

/-- A nonzero coefficient of minimal right height in a homogeneous highest
tensor is highest on the left. -/
theorem highest_rightCoeff {a : I → ℕ} {v : (T).obj.V}
    (hv : GradedHighest a (T) v) :
    ∃ j : Y.Index, rightCoeff X Y v j ≠ 0 ∧
      X.p.proj ((fun i => (a i : ℤ)) - Y.p.degree j) (rightCoeff X Y v j) = rightCoeff X Y v j ∧
      ∀ i n, 0 < n → X.obj.ρ (dp (D) .pos i n) (rightCoeff X Y v j) = 0 := by
  let z := rightCoeff X Y v
  have hn : z ≠ 0 := (map_ne_zero_iff (rightCoeff X Y) (rightCoeff X Y).injective).mpr hv.ne_zero
  obtain ⟨j,hj,hm⟩ := Finset.exists_min_image z.support (fun l => t.height (Y.p.degree l))
    (Finsupp.support_nonempty_iff.mpr hn)
  refine ⟨j, Finsupp.mem_support_iff.mp hj, ?_, fun i n hn => ?_⟩
  · rw [← rightCoeff_proj, hv.proj]
  have ev : v = ∑ l ∈ z.support, z l ⊗ₜ[ℂ] Y.p.basis l := by
    have e : (rightCoeff X Y).symm z = v := (rightCoeff X Y).symm_apply_apply _
    exact e.symm.trans (TensorProduct.equivFinsuppOfBasisRight_symm_apply Y.p.basis z)
  have e := congrArg (fun w => rightCoeff X Y w j) (hv.killed i n hn)
  rw [ev, map_sum, map_sum, Finsupp.finsetSum_apply, map_zero, Finsupp.zero_apply,
    Finset.sum_eq_single_of_mem j hj] at e
  · rw [coeff_raise X Y i n _ _ _ le_rfl, ite_eq_left rfl] at e
    exact (smul_eq_zero.mp e).resolve_left (pow_ne_zero _ (Units.ne_zero _))
  · intro l hl hne
    rw [coeff_raise X Y i n _ _ _ (hm l hl), ite_eq_right hne]

end CatLib.WZW.DynkinType
