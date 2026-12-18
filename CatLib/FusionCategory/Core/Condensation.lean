/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 23:46:59 +08:00
-/
module

public import CatLib.FusionCategory.Core.Solvability
public import CatLib.FusionCategory.Composition.Reduction

/-! # Weak group-theoreticality and integrality survive condensation -/

@[expose] public section
noncomputable section
namespace CatLib.Witt
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
open LocalModules
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] (X : Model k)
  (A : X.C) [MonObj A] (h : IsConnectedEtaleAlgebraObject k A)

theorem Model.condense_weak (w : IsWeaklyGroupTheoreticalFusion k X.C) :
    letI := braidedFusion k A h
    IsWeaklyGroupTheoreticalFusion k (LocalModules A) := by
  let := h.1.1
  let := RightModules.rigid k A h.1.2
  let := RightModules.fusion k A h
  let := braidedFusion k A h
  let := (braidedFusion k A h).rigid
  let F := (rightModuleMonad A).free
  let := isTensorFunctor_of_fusion k F
  have dom : IsDominant F := by
    intro M
    obtain ⟨r⟩ := RightModules.nonempty_freeRetract h.1.2 M
    exact ⟨M.A,M,r.i,𝟙 _,inferInstance,inferInstance⟩
  exact (w.quotient F dom).of_full (IsLocalModule A).ι

omit [CharZero k] in
theorem Model.condense_integral (int : IsIntegralFusion (C := X.C) k) :
    letI := braidedFusion k A h
    IsIntegralFusion (C := LocalModules A) k := by
  let := h.1.1
  let := RightModules.rigid k A h.1.2
  let := RightModules.fusion k A h
  let := braidedFusion k A h
  let := (braidedFusion k A h).rigid
  let := SimpleClass.fintype k (RightModules A)
  let F := (rightModuleMonad A).free
  have dom : IsDominant F := by
    intro M
    obtain ⟨r⟩ := RightModules.nonempty_freeRetract h.1.2 M
    exact ⟨M.A,M,r.i,𝟙 _,inferInstance,inferInstance⟩
  intro M
  rw [← LocalModules.fpDim_inclusion k A h M]
  exact CrossedBraiding.quotient_integral int F dom _

theorem Model.weak_order (w : IsWeaklyGroupTheoreticalFusion k X.C) :
    ∃ n : ℕ, n ≠ 0 ∧ fusionGlobalFPDim (C := X.C) k = n := by
  let := SimpleClass.fintype k X.C
  obtain ⟨z,hz⟩ := w.weaklyIntegral
  have pos : 1 ≤ z := by exact_mod_cast (hz ▸ one_le_fusionGlobalFPDim k X.C)
  exact ⟨z.toNat,by omega,hz.trans (by exact_mod_cast (Int.toNat_of_nonneg (by omega : 0 ≤ z)).symm)⟩

open Deequivariantization FusionSeries
variable {X} {G : Type u} [Group G] [Fintype G] (j : LinearBraidedEmbedding k (FDRep k G) X.C)

include j in
theorem square_dvd (w : IsWeaklyGroupTheoreticalFusion k X.C)
    {n : ℕ} (size : fusionGlobalFPDim (C := X.C) k = n) : Nat.card G ^ 2 ∣ n := by
  let := braidedFusion k (algebra j.F).X (etale j)
  have u := X.condense_weak (algebra j.F).X (etale j) w
  obtain ⟨m,_,e⟩ := (reduce j).weak_order u
  rw [reduce_dim,size] at e
  have pos : (Nat.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  refine ⟨m,?_⟩
  exact_mod_cast ((div_eq_iff (pow_ne_zero 2 pos)).mp e).trans (mul_comm _ _)

/-- Natale, Corollary 5.2. -/
theorem solvable_of_square_divisors (w : IsWeaklyGroupTheoreticalFusion k X.C)
    {n : ℕ} (size : fusionGlobalFPDim (C := X.C) k = n)
    (force : ∀ (H : Type u) [Group H] [Finite H], Nat.card H ^ 2 ∣ n → Group.IsSolvable H) :
    IsSolvableFusion k X.C := by
  let := SimpleClass.fintype k X.C
  obtain ⟨H,g,f,i,m⟩ := CrossedBraiding.maximal_embedding k X.C
  let := force H (square_dvd (X := X) i w size)
  exact solvable_of_group i m w

end CatLib.Witt
