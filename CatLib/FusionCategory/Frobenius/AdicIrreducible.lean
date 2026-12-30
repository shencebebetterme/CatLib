/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 21:22:37 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CyclicRestriction

/-! # Recovering irreducibility from a single curve

An irreducible system on a curve with the right characteristic
polynomials forces any continuous realization in the same coefficient
field to be irreducible. A curve with surjective fundamental group map
can be used for irreducibility at the source. No surjectivity is needed
to pass from a restriction back to the ambient group.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module Set Matrix

variable {H V K : Type} [Group H] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [NormedField K] {π τ : Representation ℂ H V}

omit [FiniteDimensional ℂ V] in
theorem irreducible_of_operators [Nontrivial V]
    (span : Submodule.span ℂ (range π) = ⊤) : π.IsIrreducible := by
  refine (isSimpleOrder_iff _).mpr ⟨⟨⊥,⊤,fun e =>
    (bot_ne_top (α := Submodule ℂ V)) (congrArg Subrepresentation.toSubmodule e)⟩,?_⟩
  intro W
  by_cases e : W = ⊥
  · exact .inl e
  right
  have ne : W.toSubmodule ≠ ⊥ := fun h => e (SetLike.ext fun v =>
    show v ∈ W.toSubmodule ↔ v ∈ (⊥ : Submodule ℂ V) from by rw [h])
  obtain ⟨v,hv,nv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  obtain ⟨f,hf⟩ := Projective.exists_dual_eq_one ℂ nv
  have stable (T : End ℂ V) : T v ∈ W.toSubmodule := by
    have h : T ∈ Submodule.span ℂ (range π) := by rw [span]; trivial
    induction h using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨g,rfl⟩ := h
      exact W.apply_mem_toSubmodule g hv
    | zero => exact W.toSubmodule.zero_mem
    | add _ _ _ _ a b => exact W.toSubmodule.add_mem a b
    | smul _ _ _ h => exact W.toSubmodule.smul_mem _ h
  apply top_unique
  intro w _
  change w ∈ W.toSubmodule
  simpa only [LinearMap.smulRight_apply,hf,one_smul] using stable (f.smulRight w)

theorem adicMatrices.irreducible [Nontrivial V] (κ : ℂ ≃+* K)
    (span : Submodule.span K (range fun g => (adicMatrices κ π g).val) = ⊤) :
    π.IsIrreducible := by
  apply irreducible_of_operators
  let e := matrixPlace V κ
  have lift (T) : e.symm T ∈ Submodule.span ℂ (range π) := by
    have h : T ∈ Submodule.span K (range fun g => (adicMatrices κ π g).val) := by
      rw [span]
      trivial
    induction h using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨g,rfl⟩ := h
      change e.symm (e (π g)) ∈ _
      rw [RingEquiv.symm_apply_apply]
      exact Submodule.subset_span (mem_range_self _)
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ a b => rw [map_add]; exact Submodule.add_mem _ a b
    | smul r X _ a =>
      obtain ⟨z,rfl⟩ := κ.surjective r
      have eq : e.symm (κ z • X) = z • e.symm X := by
        apply e.injective
        rw [RingEquiv.apply_symm_apply,matrixPlace.smul,RingEquiv.apply_symm_apply]
      rw [eq]
      exact Submodule.smul_mem _ _ a
  exact top_unique fun T _ => by simpa using lift (e T)

theorem irreducible_of_character (ir : π.IsIrreducible) (eq : character π = character τ) :
    τ.IsIrreducible := by
  have : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ H) π.asModule
  obtain ⟨e,h⟩ := conjugate_of_trace π τ ir (congrFun eq)
  apply irreducible_of_operators
  apply top_unique
  intro U hU
  clear hU
  obtain ⟨T,rfl⟩ := e.conj.surjective U
  have m : T ∈ Submodule.span ℂ (range π) := by rw [span_operators π ir]; trivial
  induction m using Submodule.span_induction with
  | mem _ z =>
    obtain ⟨g,rfl⟩ := z
    exact Submodule.subset_span ⟨g,(h g).symm⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ a b => rw [map_add]; exact Submodule.add_mem _ a b
  | smul _ _ _ a => rw [map_smul]; exact Submodule.smul_mem _ _ a

theorem irreducible_on_tests [TopologicalSpace H] {ι : ℂ →+* K} {D : Set H}
    (d : Dense D) (c : PlaceContinuous ι π) (ir : π.IsIrreducible)
    (t : PlaceContinuous ι τ) (eq : ∀ x ∈ D, character π x = character τ x) :
    τ.IsIrreducible := by
  apply irreducible_of_character ir
  funext x
  apply ι.injective
  exact (isClosed_eq (c (LinearMap.trace ℂ V)) (t (LinearMap.trace ℂ V))).closure_subset_iff.mpr
    (fun y hy => congrArg ι (eq y hy)) (d x)

end CatLib.Frobenius.External.Companion
