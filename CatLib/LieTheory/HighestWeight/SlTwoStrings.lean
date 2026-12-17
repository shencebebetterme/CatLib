/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 19:01:36 +08:00
-/
module

public import Mathlib.Algebra.Lie.Sl2
public import Mathlib.Algebra.Lie.Semisimple.Basic

/-! # Primitive strings in representations of sl₂ -/

@[expose] public section

namespace CatLib.LieTheory

open LieModule Module
variable {K L V : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]
    {h e f : L} {v : V} (t : IsSl2Triple h e f) {n : ℕ} (hv : t.HasPrimitiveVectorWith v (n : K))
local notation "ψ" => fun k : ℕ ↦ ((toEnd K L V f) ^ k) v
include hv in
omit [CharZero K] in
/-- The first weight below a dominant string is primitive whenever its vector survives. -/
theorem slTwo_reflectedPrimitive (hn : ψ (n+1) ≠ 0) : t.HasPrimitiveVectorWith (ψ (n+1)) (-(n:K)-2) := by
  refine ⟨hn, (hv.lie_h_pow_toEnd_f _).trans ?_, (hv.lie_e_pow_succ_toEnd_f _).trans (by simp)⟩
  congr 1
  push_cast
  ring
include hv in
/-- The first n+1 lowering vectors are nonzero and have pairwise distinct eigenvalues. -/
theorem slTwo_string_independent : LinearIndependent K (fun i : Fin (n+1) ↦ ψ i.val) := by
  apply (toEnd K L V h).eigenvectors_linearIndependent' (fun i : Fin (n+1) ↦ (n:K)-2*i.val)
  · intro i j heq
    apply Fin.ext
    exact_mod_cast (by simpa using heq : (i:K) = (j:K))
  · intro i
    exact (Module.End.hasEigenvector_iff).mpr ⟨Module.End.mem_eigenspace_iff.mpr (hv.lie_h_pow_toEnd_f i.val), hv.pow_toEnd_f_ne_zero_of_eq_nat rfl (by omega)⟩

variable [FiniteDimensional K V] [IsIrreducible K L V]
include hv in
/-- In an irreducible module for a spanning triple, the lowering string spans the module. -/
theorem slTwo_string_span (span : ∀ x : L, ∃ a b c : K, x = a • e + b • f + c • h) :
    Submodule.span K (Set.range fun i : Fin (n+1) ↦ ψ i.val) = ⊤ := by
  let S := Submodule.span K (Set.range fun i : Fin (n+1) ↦ ψ i.val)
  have inn (i : ℕ) (hi : i ≤ n) : ψ i ∈ S := Submodule.subset_span ⟨⟨i, by omega⟩, rfl⟩
  have stable (x : L) (y : V) (hy : y ∈ S) : ⁅x,y⁆ ∈ S := by
    induction hy using Submodule.span_induction with
    | zero => simp
    | add u v _ _ hu hv => rw [lie_add]; exact S.add_mem hu hv
    | smul k u _ hu => rw [lie_smul]; exact S.smul_mem k hu
    | mem y hy =>
      obtain ⟨i,rfl⟩ := hy
      obtain ⟨a,b,c,rfl⟩ := span x
      rw [add_lie,add_lie,smul_lie,smul_lie,smul_lie]
      apply S.add_mem (S.add_mem (S.smul_mem a ?_) (S.smul_mem b ?_)) (S.smul_mem c ?_)
      · change ⁅e, (toEnd K L V f ^ i.val) v⁆ ∈ S
        cases hi : i.val with
        | zero => simp [hv.lie_e]
        | succ k =>
          rw [hv.lie_e_pow_succ_toEnd_f]
          exact S.smul_mem _ (inn k (by omega))
      · rw [hv.lie_f_pow_toEnd_f]
        by_cases he : i.val = n
        · rw [he, hv.pow_toEnd_f_eq_zero_of_eq_nat rfl]; exact S.zero_mem
        · exact inn _ (by omega)
      · rw [hv.lie_h_pow_toEnd_f]
        exact S.smul_mem _ (inn _ (by omega))
  let N : LieSubmodule K L V := { __ := S, lie_mem := fun {x y} hy ↦ stable x y hy }
  have hne : N ≠ ⊥ := by
    intro hz
    have hvm : v ∈ N := by simpa [N] using inn 0 (Nat.zero_le _)
    exact hv.ne_zero (by simpa [hz] using hvm)
  exact congrArg LieSubmodule.toSubmodule ((IsSimpleOrder.eq_bot_or_eq_top N).resolve_left hne)
/-- A basis consisting of successive lowering operators on the primitive vector. -/
noncomputable def slTwo_stringBasis (span : ∀ x : L, ∃ a b c : K, x = a • e + b • f + c • h) :
    Basis (Fin (n+1)) K V :=
  Basis.mk (slTwo_string_independent t hv) (slTwo_string_span t hv span).ge
include hv in
/-- The dimension of a simple module with primitive weight n is n+1. -/
theorem slTwo_string_finrank (span : ∀ x : L, ∃ a b c : K, x = a • e + b • f + c • h) :
    finrank K V = n+1 := by simpa using finrank_eq_card_basis (slTwo_stringBasis t hv span)
end CatLib.LieTheory
