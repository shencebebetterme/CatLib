/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 19:04:24 +08:00
-/
module

public import Mathlib.Algebra.Lie.Weights.Killing
public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! # The complement of the root hyperplanes inside a Cartan -/

@[expose] public section
namespace CatLib.LieTheory
open LieAlgebra LieModule Module Polynomial
open scoped Polynomial
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [IsKilling K L] (H : LieSubalgebra K L) [H.IsCartanSubalgebra]

omit [IsKilling K L] in
/-- Every Cartan contains an element away from all its root hyperplanes. -/
theorem exists_cartan_avoiding_roots : ∃ x : H, ∀ α : Weight K H L, α.IsNonZero → α x ≠ 0 := by
  classical
  let R := {α : Weight K H L // α.IsNonZero}
  obtain ⟨x,hx⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (fun α : R => α.val.toLinear K H L) (fun α => Function.ne_iff.mp α.property)
  exact ⟨x, fun α hα => hx ⟨α,hα⟩⟩

/-- Away from the root hyperplanes of H, the centralizer is exactly H. A polynomial
in ad(x) kills every root space and acts by a nonzero scalar on H. -/
theorem cartan_centralizer_of_avoiding_roots (x : H)
    (hx : ∀ α : Weight K H L, α.IsNonZero → α x ≠ 0) :
    (ad K L (x : L)).ker = H.toSubmodule := by
  classical
  let R := {α : Weight K H L // α.IsNonZero}
  let := Fintype.ofFinite R
  let p : K[X] := ∏ α : R, (X - C (α.val x))
  let T := ad K L (x : L)
  have p0 : p.eval 0 ≠ 0 := by
    simp [p, Polynomial.eval_prod, Finset.prod_ne_zero_iff]
    exact fun a => hx a.val a.property
  have root (α : Weight K H L) (hα : α.IsNonZero) : p.eval (α x) = 0 := by
    simp only [p, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨α,hα⟩ : R)) (sub_self _)
  have killsH (y : H) : T (y : L) = 0 := congrArg Subtype.val (trivial_lie_zero H H x y)
  have all : (⊤ : Submodule K L) ≤ H.toSubmodule.comap (aeval T p) := by
    have span := congrArg LieSubmodule.toSubmodule (cartan_sup_iSup_rootSpace_eq_top H)
    simp only [LieSubmodule.sup_toSubmodule, LieSubmodule.iSup_toSubmodule] at span
    rw [← show _ = (⊤ : Submodule K L) from span]
    refine sup_le ?_ (iSup_le fun α => iSup_le fun hα => ?_)
    · intro y hy
      change aeval T p y ∈ H
      rw [End.aeval_apply_of_mem_apply_eq_smul (μ := 0) (by simpa using killsH ⟨y,hy⟩)]
      exact H.smul_mem _ hy
    · intro y hy
      change aeval T p y ∈ H
      rw [End.aeval_apply_of_mem_apply_eq_smul (IsKilling.lie_eq_smul_of_mem_rootSpace hy x),
        root α hα, zero_smul]
      exact H.zero_mem
  apply le_antisymm
  · intro y hy
    have hm := all (x := y) Submodule.mem_top
    change aeval T p y ∈ H at hm
    rw [End.aeval_apply_of_mem_apply_eq_smul (μ := 0) (by simpa using (show T y = 0 from hy))] at hm
    simpa [smul_smul, p0] using H.smul_mem (p.eval 0)⁻¹ hm
  · intro y hy
    exact killsH ⟨y,hy⟩

end CatLib.LieTheory
