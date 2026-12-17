/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:29:04 +08:00
-/
module

public import CatLib.HopfAlgebra.Cosemisimple
public import Mathlib.RepresentationTheory.AlgebraRepresentation.Basic

/-! # Pointedness from the dual algebra (EGNO 1.9.14)

If commutators act trivially on a simple module, every algebra element
acts by a module endomorphism. Schur's lemma makes these endomorphisms
scalar over an algebraically closed field. This argument only requires
finite dimension for the simple module itself.
-/

@[expose] public section
noncomputable section
namespace CatLib

universe u v w
variable {k : Type u} [Field k]

/-- Stable subspaces are precisely dual submodules. This direction does
not require the vector space to be finite dimensional. -/
theorem RightCoaction.isSimpleModule_of_stable
    {C : Type v} [AddCommGroup C] [Module k C] [Coalgebra k C]
    {V : Type w} [AddCommGroup V] [Module k V] [Nontrivial V]
    (ρ : RightCoaction k C V)
    (hs : ∀ W : Submodule k V, ρ.IsStable k W → W = ⊥ ∨ W = ⊤) :
    letI := ρ.dualModule
    IsSimpleModule (WithConv (C →ₗ[k] k)) V := by
  let := ρ.dualModule
  have := ρ.dualModule_tower
  refine { eq_bot_or_eq_top := fun P => ?_ }
  have hP : ρ.IsStable k (P.restrictScalars k) :=
    (ρ.isStable_iff_submodule (fun _ _ => rfl) _).mpr ⟨P, rfl⟩
  rcases hs _ hP with h | h
  · left
    exact Submodule.restrictScalars_injective k (WithConv (C →ₗ[k] k)) V h
  · right
    exact Submodule.restrictScalars_injective k (WithConv (C →ₗ[k] k)) V h

/-- A finite-dimensional simple module over an algebra commutative modulo
its Jacobson radical has dimension one over an algebraically closed field. -/
theorem finrank_simple_of_commutative_mod_jacobson
    (k : Type u) [Field k] [IsAlgClosed k] {A : Type v} [Ring A] [Algebra k A]
    (V : Type w) [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V]
    [IsSimpleModule A V] [FiniteDimensional k V]
    (h : ∀ a b : A, a * b - b * a ∈ Ring.jacobson A) : Module.finrank k V = 1 := by
  have : Nontrivial V := IsSimpleModule.nontrivial A V
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  apply (finrank_eq_one_iff_of_nonzero' v hv).mpr
  intro w
  obtain ⟨a, ha⟩ := IsSimpleModule.toSpanSingleton_surjective A hv w
  let f : Module.End A V :=
    { toFun := fun x => a • x
      map_add' := smul_add a
      map_smul' b x := by
        have z := Module.mem_annihilator.mp
          (IsSemisimpleModule.jacobson_le_annihilator A V (h a b)) x
        rw [sub_smul, mul_smul, mul_smul, sub_eq_zero] at z
        exact z }
  obtain ⟨t, ht⟩ := (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed k).2 f
  exact ⟨t, (LinearMap.congr_fun ht v).trans ha⟩

/-- The converse in EGNO 1.9.14. The coalgebra may be infinite dimensional. -/
theorem isPointedCoalgebra_of_commutative_mod_jacobson [IsAlgClosed k]
    {C : Type v} [AddCommGroup C] [Module k C] [Coalgebra k C]
    (h : ∀ a b : WithConv (C →ₗ[k] k), a * b - b * a ∈ Ring.jacobson (WithConv (C →ₗ[k] k))) :
    IsPointedCoalgebra k C := by
  intro n ρ hn hs
  have : NeZero n := ⟨hn⟩
  let := ρ.dualModule
  have := ρ.dualModule_tower
  have := ρ.isSimpleModule_of_stable hs
  simpa using finrank_simple_of_commutative_mod_jacobson k (Fin n → k) h

end CatLib
