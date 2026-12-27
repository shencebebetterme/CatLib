/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.BraidGroup.Hecke.Seminormal.Specht
public import CatLib.BraidGroup.Hecke.Rescale
public import CatLib.HopfAlgebra.FDRepDensity

@[expose] public section
/-! # Specht modules in Jimbo's normalization

The generator on a single row has eigenvalue q. The rescaling transports
the full action from the seminormal modules at the square parameter.
-/

noncomputable section
namespace CatLib.HeckeAlgebra.Seminormal
open CategoryTheory Hopf Module
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] (q : kˣ) (hg : IsGeneric ((q:k) * q)) {n : ℕ}
local notation "a" => ((q:k) - ((q⁻¹ : kˣ):k))

theorem jimboEquiv_symm_T (i : Fin (n - 1)) :
    (jimboEquiv q n).symm (T a 1 i) = ((q⁻¹:kˣ):k) • T ((q:k) * q - 1) ((q:k) * q) i := by
  apply (jimboEquiv q n).injective
  rw [AlgEquiv.apply_symm_apply, map_smul, jimboEquiv_T, smul_smul, Units.inv_mul, one_smul]

/-- The Specht module for the parameter pair (q - q⁻¹, 1). -/
def spechtRep (μ : YD n) : FDRep k (HeckeAlgebra k a 1 n) where
  V := Specht hg μ
  ρ := (Algebra.lsmul k k (Specht hg μ)).comp (jimboEquiv q n).symm.toAlgHom

theorem spechtRep_nontrivial (μ : YD n) : Nontrivial (spechtRep q hg μ).V :=
  Specht.nontrivial hg μ

theorem spechtRep_joint (f : ∀ μ : YD n, Module.End k (spechtRep q hg μ).V) :
    ∃ x, ∀ μ, (spechtRep q hg μ).ρ x = f μ := by
  obtain ⟨x, hx⟩ := Specht.action_surjective hg n f
  refine ⟨jimboEquiv q n x, fun μ => ?_⟩
  change SimpleFamily.action k _ (fun η : YD n => Specht hg η)
    ((jimboEquiv q n).symm (jimboEquiv q n x)) μ = f μ
  rw [AlgEquiv.symm_apply_apply, hx]

theorem spechtRep_surjective (μ : YD n) : Function.Surjective (spechtRep q hg μ).ρ :=
  FDRep.surjective_of_joint (V := spechtRep q hg) (spechtRep_joint q hg) μ

theorem spechtRep_irreducible (μ : YD n) : IsIrreducibleRep (spechtRep q hg μ).ρ := by
  have := spechtRep_nontrivial q hg μ
  exact isIrreducibleRep_of_surjective (spechtRep_surjective q hg μ)

theorem spechtRep_pairwise : Pairwise fun μ ν : YD n =>
    IsEmpty (spechtRep q hg μ ≅ spechtRep q hg ν) := by
  have := spechtRep_nontrivial (n := n) q hg
  exact FDRep.pairwise_of_joint (V := spechtRep q hg) (spechtRep_joint q hg)

theorem spechtRep_T_of_row (μ : YD n) (h : μ.1.colLen 0 = 1) (i : Fin (n - 1)) :
    (spechtRep q hg μ).ρ (T a 1 i) = (q : k) • 1 := by
  have hrow : ∀ c ∈ μ.1.cells, c.1 = 0 := fun c hc => by
    have h0 : (c.1, 0) ∈ μ.1 := μ.1.isLowerSet
      (show ((c.1, 0) : ℕ × ℕ) ≤ c from ⟨le_rfl, Nat.zero_le _⟩) hc
    rw [YoungDiagram.mem_iff_lt_colLen, h] at h0
    omega
  refine LinearMap.ext fun (w : Specht hg μ) => ?_
  change (jimboEquiv q n).symm (T a 1 i) • w = (q : k) • w
  rw [jimboEquiv_symm_T, smul_assoc, Specht.T_smul_of_row hg μ hrow, smul_smul,
    Units.inv_mul_cancel_left]

theorem finrank_spechtRep_of_row (μ : YD n) (h : μ.1.colLen 0 = 1) :
    Module.finrank k (spechtRep q hg μ).V = 1 := by
  obtain ⟨hnt, hsimple⟩ := spechtRep_irreducible q hg μ
  obtain ⟨x, hx⟩ := exists_ne (0 : (spechtRep q hg μ).V)
  have hW : k ∙ x = ⊤ := by
    refine (hsimple (k ∙ x) fun z w hw => ?_).resolve_left fun hbot =>
      hx ((Submodule.span_singleton_eq_bot).1 hbot)
    induction z using HeckeAlgebra.induction_on generalizing w with
    | scalar r =>
      rw [AlgHom.commutes, Module.algebraMap_end_apply]
      exact Submodule.smul_mem _ r hw
    | gen i =>
      rw [spechtRep_T_of_row q hg μ h i, LinearMap.smul_apply, Module.End.one_apply]
      exact Submodule.smul_mem _ _ hw
    | add z b ha hb => rw [map_add, LinearMap.add_apply]; exact add_mem (ha w hw) (hb w hw)
    | mul z b ha hb => rw [map_mul, Module.End.mul_apply]; exact ha _ (hb w hw)
  rw [← finrank_top k (spechtRep q hg μ).V, ← hW]
  exact finrank_span_singleton hx

end CatLib.HeckeAlgebra.Seminormal
