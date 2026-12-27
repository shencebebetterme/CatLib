/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.BraidGroup.Hecke.Seminormal.Jimbo
public import CatLib.BraidGroup.Hecke.Seminormal.Trace
public import Mathlib.Algebra.Polynomial.Laurent

@[expose] public section
/-! # Characters of the Specht representations in Jimbo normalization -/

noncomputable section
namespace CatLib.HeckeAlgebra.Seminormal
open CategoryTheory Hopf
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {k : Type*} [Field k] {v : kˣ} (hv : IsGeneric ((v:k) * v)) {n : ℕ}

/-- Every irreducible representation is isomorphic to a Specht representation. -/
theorem exists_iso_spechtRep (S : Hopf.FDRep k (HeckeAlgebra k ((v : k) - ((v⁻¹ : kˣ) : k)) 1 n))
    (hS : Hopf.IsIrreducibleRep S.ρ) :
    ∃ ν : YD n, Nonempty (S ≅ spechtRep v hv ν) := by
  let _ : Module (HeckeAlgebra k ((v : k) * v - 1) ((v : k) * v) n) S.V :=
    Module.compHom S.V (S.ρ.comp (jimboEquiv v n).toAlgHom).toRingHom
  have hsmul : ∀ (a : HeckeAlgebra k ((v : k) * v - 1) ((v : k) * v) n) (x : S.V),
      a • x = S.ρ ((jimboEquiv v n) a) x := fun _ _ => rfl
  have : IsScalarTower k (HeckeAlgebra k ((v : k) * v - 1) ((v : k) * v) n) S.V :=
    ⟨fun c a x => by rw [hsmul, hsmul, map_smul, map_smul, LinearMap.smul_apply]⟩
  have : Nontrivial S.V := hS.1
  have : IsSimpleModule (HeckeAlgebra k ((v : k) * v - 1) ((v : k) * v) n) S.V := by
    refine @IsSimpleModule.mk _ _ _ _ _ ?_
    refine { exists_pair_ne := exists_pair_ne _, eq_bot_or_eq_top := fun W => ?_ }
    rcases hS.2 (W.restrictScalars k) (fun a w hw => by
      have h := W.smul_mem ((jimboEquiv v n).symm a) (show w ∈ W from hw)
      rw [hsmul, AlgEquiv.apply_symm_apply] at h
      exact h) with h | h
    · exact Or.inl ((Submodule.restrictScalars_eq_bot_iff ..).1 h)
    · exact Or.inr ((Submodule.restrictScalars_eq_top_iff ..).1 h)
  obtain ⟨ν, ⟨e⟩⟩ := Specht.exists_linearEquiv_of_isSimpleModule (m := n) hv S.V
  refine ⟨ν, ⟨Hopf.FDRep.isoOfLinearEquiv (e.symm.restrictScalars k) fun a => ?_⟩⟩
  refine LinearMap.ext fun x => ?_
  have h := e.symm.map_smul ((jimboEquiv v n).symm a) x
  rw [hsmul, AlgEquiv.apply_symm_apply] at h
  exact h

/-- The character of a word as a Laurent polynomial over the integers. -/
def spechtCharacter (μ : YD n) (w : List (Fin (n-1))) : LaurentPolynomial ℤ :=
  LaurentPolynomial.T (-(w.length : ℤ)) *
    (tracePolynomial μ w).eval₂ LaurentPolynomial.C (LaurentPolynomial.T 2)

theorem jimboEquiv_symm_prod_T (v : kˣ) (w : List (Fin (n-1))) :
    (jimboEquiv v n).symm (w.map (T ((v:k) - ((v⁻¹:kˣ):k)) 1)).prod =
      ((v⁻¹:kˣ):k)^w.length • (w.map (T ((v:k)*v-1) ((v:k)*v))).prod := by
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, map_mul, jimboEquiv_symm_T, ih,
      smul_mul_assoc, mul_smul_comm, smul_smul, pow_succ]

/-- Traces of arbitrary generator words specialize from the Laurent polynomial. -/
theorem trace_spechtRep (μ : YD n) (w : List (Fin (n-1))) :
    LinearMap.trace k _ ((spechtRep v hv μ).ρ (w.map (T _ _)).prod) =
      LaurentPolynomial.eval₂ (Int.castRingHom k) v (spechtCharacter μ w) := by
  change LinearMap.trace k (Std μ.1.cells n →₀ k)
    (yrep hv μ ((jimboEquiv v n).symm (w.map (T _ _)).prod)) = _
  rw [jimboEquiv_symm_prod_T, map_smul, map_smul, spechtCharacter, map_mul,
    LaurentPolynomial.eval₂_T_neg_n, smul_eq_mul, eval_tracePolynomial]
  refine congrArg₂ (· * ·) (Units.val_pow_eq_pow_val _ _).symm ?_
  rw [Polynomial.hom_eval₂]
  refine congrArg₂ (Polynomial.eval₂ · · _) (RingHom.ext_int _ _) ?_
  rw [LaurentPolynomial.eval₂_T, zpow_two, Units.val_mul]

/-- Distinct Specht representations have distinct characters, in any characteristic
admitting a generic square parameter. -/
theorem eq_of_trace_spechtRep_eq {μ ν : YD n}
    (h : ∀ w : List (Fin (n - 1)),
      LinearMap.trace k _ ((spechtRep v hv μ).ρ (w.map (T _ _)).prod) =
        LinearMap.trace k _ ((spechtRep v hv ν).ρ (w.map (T _ _)).prod)) : μ = ν := by
  classical
  have hspan : ∀ x, x ∈ Submodule.span k (Set.range fun w : List (Fin (n - 1)) =>
      (w.map (T ((v : k) - ((v⁻¹ : kˣ) : k)) 1 (n := n))).prod) := by
    intro x
    induction x using HeckeAlgebra.induction_on with
    | scalar r =>
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨[], rfl⟩)
    | gen i => exact Submodule.subset_span ⟨[i], List.prod_singleton⟩
    | add a b ha hb => exact add_mem ha hb
    | mul a b ha hb =>
      have h' := Submodule.mul_mem_mul ha hb
      rw [Submodule.span_mul_span] at h'
      refine Submodule.span_mono ?_ h'
      rintro _ ⟨_, ⟨w, rfl⟩, _, ⟨w', rfl⟩, rfl⟩
      exact ⟨w ++ w', by simp [List.map_append, List.prod_append]⟩
  have hall : (LinearMap.trace k _).comp (spechtRep v hv μ).ρ.toLinearMap =
      (LinearMap.trace k _).comp (spechtRep v hv ν).ρ.toLinearMap := by
    refine LinearMap.ext fun x => ?_
    induction hspan x using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w, rfl⟩ := hy
      exact h w
    | zero => simp
    | add a b _ _ ha hb => simp only [map_add, ha, hb]
    | smul c a _ ha => simp only [map_smul, ha]
  by_contra hne
  have := spechtRep_nontrivial v hv μ
  obtain ⟨u, hu⟩ := exists_ne (0 : (spechtRep v hv μ).V)
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one k hu
  obtain ⟨x, hx⟩ := spechtRep_joint v hv (Pi.single μ (φ.smulRight u))
  have he := LinearMap.congr_fun hall x
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at he
  rw [hx, hx, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hne), map_zero,
    LinearMap.trace_smulRight, hφ] at he
  exact one_ne_zero he

end CatLib.HeckeAlgebra.Seminormal
