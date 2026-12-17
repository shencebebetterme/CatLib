/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 18:09:15 +08:00
-/
module

public import CatLib.LieTheory.SolvableTrace
public import Mathlib.LinearAlgebra.Basis.Fin

/-! # An ordered basis adapted to a solvable Lie algebra action -/

@[expose] public section
namespace CatLib.LieTheory
open Module LieAlgebra

/-- Lie's theorem in upper triangular form (Kirillov 5.30).
The first `i+1` basis vectors span an invariant space for each `i`.
A maximal proper submodule has one-dimensional quotient, so its
adapted basis can be extended by any vector outside the submodule. -/
theorem exists_upperTriangular_basis (K L V : Type*) [Field K] [IsAlgClosed K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [IsSolvable L] [AddCommGroup V]
    [Module K V] [LieRingModule L V] [LieModule K L V] [FiniteDimensional K V] :
    ∃ n : ℕ, ∃ b : Basis (Fin n) K V,
      ∀ (x : L) (i : Fin n), ⁅x,b i⁆ ∈ Submodule.span K (b '' Set.Iic i) := by
  classical
  cases subsingleton_or_nontrivial V with
  | inl h => exact ⟨0, Basis.empty V, fun _ i => Fin.elim0 i⟩
  | inr h =>
    obtain ⟨N, hN, _⟩ :=
      (eq_top_or_exists_le_coatom (⊥ : LieSubmodule K L V)).resolve_left bot_ne_top
    let := quotient_isIrreducible_of_isCoatom N hN
    have dim := RepresentationTheory.finrank_eq_one_of_isSolvable_of_isIrreducible K L (V ⧸ N)
    obtain ⟨y, hy⟩ : ∃ y : V, y ∉ N := by
      by_contra! h
      exact hN.1 (top_unique fun v _ => h v)
    let q := LieSubmodule.Quotient.mk' N
    have hq : q y ≠ 0 := fun e => hy ((LieSubmodule.Quotient.mk_eq_zero N).mp e)
    have indep (c : K) (v : V) (hv : v ∈ N.toSubmodule) (e : c • y + v = 0) : c = 0 := by
      have eq := congrArg q e
      rw [map_add, map_smul, show q v = 0 from (LieSubmodule.Quotient.mk_eq_zero N).mpr hv,
        add_zero, map_zero] at eq
      exact (smul_eq_zero.mp eq).resolve_right hq
    have span (v : V) : ∃ c : K, v + c • y ∈ N.toSubmodule := by
      obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (q y) hq).mp dim (q v)
      refine ⟨-c, (LieSubmodule.Quotient.mk_eq_zero N).mp ?_⟩
      change q (v + -c • y) = 0
      rw [map_add, map_smul, neg_smul, hc, add_neg_cancel]
    obtain ⟨n, b, hb⟩ := exists_upperTriangular_basis K L N
    let B := Basis.mkFinSnoc (N := N.toSubmodule) b y indep span
    have old (i : Fin n) : B i.castSucc = (b i : V) := by
      rw [show ⇑B = _ from Basis.coe_mkFinSnoc b y indep span, Fin.snoc_castSucc]
      rfl
    refine ⟨n + 1, B, fun x i => ?_⟩
    induction i using Fin.lastCases with
    | last =>
      rw [show Set.Iic (Fin.last n) = Set.univ from Set.eq_univ_of_forall Fin.le_last,
        Set.image_univ, Basis.span_eq]
      exact Submodule.mem_top
    | cast i =>
      rw [old]
      have mem : ⁅x,(b i : V)⁆ ∈
          Submodule.map N.toSubmodule.subtype (Submodule.span K (b '' Set.Iic i)) :=
        ⟨(⁅x,b i⁆ : N), hb x i, rfl⟩
      rw [Submodule.map_span] at mem
      refine Submodule.span_mono ?_ mem
      rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      exact ⟨j.castSucc, (show j ≤ i from hj), old j⟩
termination_by Module.finrank K V
decreasing_by exact Submodule.finrank_lt (fun e => hN.1 (N.toSubmodule_eq_top.mp e))

/-- Applying Lie's theorem to the adjoint representation gives a basis
whose initial segments span ideals of all positive dimensions (Kirillov 5.32).
The empty segment gives the zero ideal. -/
theorem exists_ideal_flag_basis (K L : Type*) [Field K] [IsAlgClosed K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [IsSolvable L] [FiniteDimensional K L] :
    ∃ n : ℕ, ∃ b : Basis (Fin n) K L,
      ∀ (i : Fin n), ∃ I : LieIdeal K L, I.toSubmodule = Submodule.span K (b '' Set.Iic i) := by
  obtain ⟨n, b, hb⟩ := exists_upperTriangular_basis K L L
  refine ⟨n, b, fun i => ⟨{ toSubmodule := Submodule.span K (b '' Set.Iic i)
                            lie_mem := ?_ }, rfl⟩⟩
  intro x y hy
  induction hy using Submodule.span_induction with
  | mem y h =>
    obtain ⟨j,hj,rfl⟩ := h
    exact Submodule.span_mono (Set.image_mono (Set.Iic_subset_Iic.mpr hj)) (hb x j)
  | zero => simp
  | add y z _ _ hy hz => rw [lie_add]; exact Submodule.add_mem _ hy hz
  | smul a y _ hy => rw [lie_smul]; exact Submodule.smul_mem _ a hy

end CatLib.LieTheory
