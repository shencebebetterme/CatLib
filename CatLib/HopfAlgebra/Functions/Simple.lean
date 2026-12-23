/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 02:27:42 +08:00
-/
module

public import CatLib.HopfAlgebra.Functions.Basic
public import Mathlib.GroupTheory.QuotientGroup.Simple
import CatLib.Models.GradedVec.Twist.PointInterpolation

/-! # Simplicity of the function Hopf algebra of a finite simple group -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteFunctions
open FiniteDual Coalgebra
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false

variable {k G K : Type*} [Field k] [Group G] [Finite G] [Ring K] [Bialgebra k K]
  (j : K →ₐc[k] (G → k))

/-- The evaluation relation of a subbialgebra is compatible with multiplication. -/
theorem mul_eval {a b c d : G} (h : ∀ x, j x a = j x b) (t : ∀ x, j x c = j x d)
    (x : K) : j x (a*c) = j x (b*d) := by
  rw [← comul_apply (j x) a c,← comul_apply (j x) b d,← CoalgHomClass.map_comp_comul_apply j]
  generalize comul (R := k) x = z
  induction z with
  | tmul u v =>
    rw [TensorProduct.map_tmul]
    exact congrArg₂ (· * ·) (h u) (t v)
  | add u v hu hv => rw [map_add,map_add,map_add,hu,hv]

def invisible : Subgroup G where
  carrier := {a | ∀ x, j x a = j x 1}
  one_mem' _ := rfl
  mul_mem' {a b} ha hb x := by simpa using mul_eval j ha hb x
  inv_mem' {a} ha x := by
    have e := mul_eval j (a := a⁻¹) (b := a⁻¹) (fun _ => rfl) ha x
    simpa using e.symm

instance : (invisible j).Normal where
  conj_mem a ha b := by
    intro x
    have e := mul_eval j (a := b) (b := b) (fun _ => rfl) ha
    simpa using mul_eval j e (c := b⁻¹) (d := b⁻¹) (fun _ => rfl) x

theorem simple [IsSimpleGroup G] :
    Function.Surjective j ∨ ∀ a g, j a g = j a 1 := by
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (invisible j) with bot | top
  · left
    let := Fintype.ofFinite G
    apply surjective_of_separating_multipliers j.toAlgHom.toLinearMap
    · exact fun g => ⟨1,by change j 1 g ≠ 0; simp⟩
    intro a b ne
    have sep : ∃ v, j v a ≠ j v b := by
      by_contra! eq
      have t : a*b⁻¹ ∈ invisible j := by
        intro x
        simpa using mul_eval j eq (c := b⁻¹) (d := b⁻¹) (fun _ => rfl) x
      rw [bot,Subgroup.mem_bot,mul_inv_eq_one] at t
      exact ne t
    obtain ⟨v,hv⟩ := sep
    exact ⟨j v,hv,fun x => ⟨v*x,map_mul j v x⟩⟩
  · right
    intro a g
    exact (show g ∈ invisible j by rw [top]; trivial) a

end CatLib.FiniteFunctions
