/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:48:56 +08:00
-/
module

public import CatLib.LieTheory.OneParameter
public import Mathlib.RepresentationTheory.Semisimple
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.LinearAlgebra.Eigenspace.Semisimple
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.RingTheory.SimpleModule.Rank
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! # Intertwiners and invariant subspaces of representations of the real line -/

@[expose] public section
noncomputable section
namespace CatLib.LieTheory.RealLine
open NormedSpace Polynomial Module Multiplicative
set_option backward.isDefEq.respectTransparency false

/-- Intertwiners of one-parameter groups are exactly intertwiners of
their generators. For an invertible intertwiner this is similarity. -/
theorem intertwines_iff {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
    (f g : ℝ → B) (a b u : B)
    (f0 : f 0 = 1) (g0 : g 0 = 1) (fa : ∀ s t, f (s+t) = f s * f t)
    (ga : ∀ s t, g (s+t) = g s * g t)
    (df : HasDerivAt f a 0) (dg : HasDerivAt g b 0) :
    (∀ t, u * f t = g t * u) ↔ u * a = b * u := by
  constructor
  · intro h
    have hu := df.const_mul u
    rw [show (fun t => u * f t) = (fun t => g t * u) from funext h] at hu
    exact hu.unique (dg.mul_const u)
  intro h t
  rw [oneParameter_eq_exp f a f0 fa df, oneParameter_eq_exp g b g0 ga dg]
  have hc : SemiconjBy u (t • a) (t • b) := by rw [SemiconjBy, mul_smul_comm, smul_mul_assoc, h]
  let +nondep : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℝ B
  exact hc.exp_right

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-- A spanning family of eigenspaces annihilates the squarefree product
of the distinct spectral factors. -/
theorem diagonal_iff (a : Module.End ℂ V) :
    a.IsSemisimple ↔ (⨆ μ : ℂ, a.eigenspace μ) = ⊤ := by
  classical
  refine ⟨fun h => h.iSup_eigenspace_eq_top, fun h => ?_⟩
  let := (Module.End.finite_spectrum a).fintype
  let p := ∏ μ : spectrum ℂ a, (X - C μ.val)
  have hp : p.Separable := separable_prod_X_sub_C_iff.mpr Subtype.val_injective
  refine Module.End.isSemisimple_of_squarefree_aeval_eq_zero hp.squarefree ?_
  rw [← LinearMap.ker_eq_top, ← top_le_iff, ← h, iSup_le_iff]
  intro μ x hx
  by_cases h0 : x = 0
  · simp [h0]
  have he : a.HasEigenvector μ x := ⟨hx,h0⟩
  have hm : μ ∈ spectrum ℂ a := (Module.End.hasEigenvalue_of_hasEigenvector he).mem_spectrum
  rw [LinearMap.mem_ker, Module.End.aeval_apply_of_hasEigenvector he]
  have hz : p.eval μ = 0 := by
    unfold p
    rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨μ,hm⟩ : spectrum ℂ a)) (by simp)
  rw [hz, zero_smul]

variable (ρ : Representation ℂ (Multiplicative ℝ) V) (a : V →L[ℂ] V)
    (hd : HasDerivAt (fun t : ℝ => (ρ (ofAdd t)).toContinuousLinearMap) a 0)

/-- Bounded operators preserving a subspace form a closed real subalgebra. -/
private def preserving (P : Submodule ℂ V) : Subalgebra ℝ (V →L[ℂ] V) where
  carrier := {T | ∀ x ∈ P, T x ∈ P}
  add_mem' h k x hx := P.add_mem (h x hx) (k x hx)
  mul_mem' h k x hx := h _ (k x hx)
  zero_mem' _ _ := P.zero_mem
  one_mem' _ h := h
  algebraMap_mem' t _ hx := P.smul_of_tower_mem t hx

include hd in
theorem stable_iff (P : Submodule ℂ V) :
    (∀ g, ∀ x ∈ P, ρ g x ∈ P) ↔ P ∈ (Module.End.invtSubmodule a.toLinearMap) := by
  let f := fun t : ℝ => (ρ (ofAdd t)).toContinuousLinearMap
  have f0 : f 0 = 1 := by ext; simp [f]
  have fa (s t : ℝ) : f (s+t) = f s * f t := by ext; simp [f, ofAdd_add]
  have hc : IsClosed (preserving P : Set (V →L[ℂ] V)) :=
    (preserving P).toSubmodule.closed_of_finiteDimensional
  change (∀ g, ∀ x ∈ P, ρ g x ∈ P) ↔ a ∈ preserving P
  constructor
  · intro h
    have hρ (s : ℝ) : f s ∈ preserving P := h (ofAdd s)
    apply hc.mem_of_tendsto hd.tendsto_slope_zero
    exact Filter.Eventually.of_forall fun t =>
      (preserving P).smul_mem ((preserving P).sub_mem (hρ (0 + t)) (hρ 0)) t⁻¹
  intro h g x hx
  change f g.toAdd x ∈ P
  rw [oneParameter_eq_exp f a f0 fa hd]
  have hExp : exp (g.toAdd • a) ∈ preserving P := by
    rw [exp_eq_tsum ℝ]
    exact tsum_mem hc fun n => (preserving P).smul_mem
      (pow_mem ((preserving P).smul_mem h g.toAdd) n) _
  exact hExp x hx

/-- The lattice identification respects the underlying subspace. -/
def invariantOrder (hd : HasDerivAt (fun t : ℝ => (ρ (ofAdd t)).toContinuousLinearMap) a 0) :
    Subrepresentation ρ ≃o (Module.End.invtSubmodule a.toLinearMap) where
  toFun P := ⟨P.toSubmodule, (stable_iff ρ a hd _).mp fun g _ hx => P.apply_mem_toSubmodule g hx⟩
  invFun Q := ⟨Q.val, fun g x hx => (stable_iff ρ a hd _).mpr Q.property g x hx⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

include hd in
theorem completely_reducible_iff :
    ρ.IsSemisimpleRepresentation ↔ (⨆ μ : ℂ, Module.End.eigenspace a.toLinearMap μ) = ⊤ := by
  rw [← diagonal_iff, Module.End.isSemisimple_iff']
  exact (invariantOrder ρ a hd).complementedLattice_iff.trans (complementedLattice_iff _)

theorem irreducible_iff : ρ.IsIrreducible ↔ finrank ℂ V = 1 := by
  refine ⟨fun _ => Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative ρ, fun h => ?_⟩
  have hs : IsSimpleOrder (Submodule ℂ V) := is_simple_module_of_finrank_eq_one h
  have hn : (⊥ : Subrepresentation ρ) ≠ ⊤ := fun he =>
    hs.bot_ne_top (congrArg Subrepresentation.toSubmodule he)
  have : Nontrivial (Subrepresentation ρ) := ⟨_,_,hn⟩
  exact ⟨fun P => (hs.eq_bot_or_eq_top P.toSubmodule).imp
    (fun e => Subrepresentation.toSubmodule_injective e)
    (fun e => Subrepresentation.toSubmodule_injective e)⟩

end CatLib.LieTheory.RealLine
