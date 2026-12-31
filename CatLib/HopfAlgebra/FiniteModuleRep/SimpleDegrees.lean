/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 22:51:18 +08:00
-/
module

public import CatLib.HopfAlgebra.Kaplansky
public import CatLib.HopfAlgebra.FiniteModuleRep.Abelian
public import Mathlib.CategoryTheory.Simple

/-! # The dimensions of simple modules in arbitrary universes

The categorical representation lives over a vector space in the universe
of the field. A cyclic generator makes the given simple module finite over
the field, and a basis puts the action on a small coordinate space.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteModuleRep
open CategoryTheory Module
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {k A : Type*} [Field k] [Ring A] [Algebra k A]

theorem simple_of_orbits (X : FiniteModuleRep k A) [Nontrivial X.V]
    (orbit : ∀ x : X.V, x ≠ 0 → ∀ y : X.V, ∃ a : A, X.ρ a x = y) : Simple X := by
  refine ⟨fun {Y} f _ => ⟨?_,?_⟩⟩
  · intro iso zero
    obtain ⟨v,hv⟩ := exists_ne (0 : X.V)
    have epi := (forget k A).map_epi f
    obtain ⟨u,hu⟩ := (ModuleCat.epi_iff_surjective _).mp epi v
    change f.hom.hom u = v at hu
    rw [zero] at hu
    exact hv hu.symm
  · intro ne
    obtain ⟨u,hu⟩ : ∃ u, f.hom.hom u ≠ 0 := by
      by_contra! h
      exact ne (hom_ext (ModuleCat.hom_ext (LinearMap.ext h)))
    have epi : Epi f := by
      apply (forget k A).epi_of_epi_map
      apply (ModuleCat.epi_iff_surjective _).mpr
      intro v
      obtain ⟨a,ha⟩ := orbit _ hu v
      exact ⟨Y.ρ a u,(f.comm a u).trans ha⟩
    exact isIso_of_mono_of_epi f

variable [FiniteDimensional k A]

/-- The dimension of a simple module occurs in the category of finite
representations even when the module and the field have different universes. -/
theorem simple_degree (V : Type*) [AddCommGroup V] [Module k V] [Module A V]
    [IsScalarTower k A V] (h : IsSimpleModule A V) :
    ∃ X : FiniteModuleRep k A, Simple X ∧ finrank k V = finrank k X.V := by
  obtain ⟨nt,cyclic⟩ := isSimpleModule_iff_toSpanSingleton_surjective.mp h
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  let := Module.Finite.of_surjective (LinearMap.toSpanSingleton A V v) (cyclic v hv)
  let : FiniteDimensional k V := Module.Finite.trans A V
  let e := (Module.finBasis k V).equivFun
  let X : FiniteModuleRep k A := {
    V := ModuleCat.of k (Fin (finrank k V) → k)
    ρ := (e.conjAlgEquiv k).toAlgHom.comp (Algebra.lsmul k k V) }
  let : Nontrivial X.V := e.injective.nontrivial
  refine ⟨X,simple_of_orbits X ?_,e.finrank_eq⟩
  intro x hx y
  have nz : e.symm x ≠ 0 := fun eq => hx (e.symm.injective (eq.trans e.symm.map_zero.symm))
  obtain ⟨a,ha⟩ := cyclic _ nz (e.symm y)
  exact ⟨a,(congrArg e ha).trans (e.apply_symm_apply y)⟩

theorem isOfFrobeniusType_of_degrees
    (h : ∀ X : FiniteModuleRep k A, Simple X → finrank k X.V ∣ finrank k A) :
    Algebra.IsOfFrobeniusType k A := by
  intro V _ _ _ _ s
  obtain ⟨X,sX,e⟩ := simple_degree (k := k) V s
  rw [e]
  exact h X sX

end CatLib.FiniteModuleRep
