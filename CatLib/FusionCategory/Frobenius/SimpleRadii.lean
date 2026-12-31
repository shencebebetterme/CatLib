/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 17:14:41 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CyclicQuotients
public import CatLib.FusionCategory.Frobenius.NormalRestriction
public import CatLib.FusionCategory.Frobenius.SemisimpleBlocks
public import CatLib.FusionCategory.Frobenius.TraceSplitting

/-! # Restrictions and tests on the simple arithmetic factors -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Weights
open Module LinearMap
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open Companion.Diagonal

variable {A B V L : Type} [Group A] [Group B] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {ρ : Representation ℂ A V}

/-- Choose a minimal nonzero subrepresentation, retaining both
diagonal representations on explicit vector spaces. -/
theorem atom (ρ : Representation ℂ A V) [Nontrivial V] :
    ∃ (P Q : Submodule ℂ V) (d : IsCompl P Q) (h : ∀ g, ∀ x ∈ P, ρ g x ∈ P),
      P ≠ ⊥ ∧ Q ≠ ⊤ ∧ (inside d ρ h).IsIrreducible := by
  have ex : ∃ n : ℕ, ∃ U : Subrepresentation ρ, U ≠ ⊥ ∧ finrank ℂ U.toSubmodule = n :=
    ⟨_,⊤,fun e => top_ne_bot (α := Submodule ℂ V) (congrArg Subrepresentation.toSubmodule e),rfl⟩
  obtain ⟨U,hU,e⟩ := Nat.find_spec ex
  have a : IsAtom U := by
    refine ⟨hU,fun T ht => ?_⟩
    by_contra ne
    have l : T.toSubmodule < U.toSubmodule := lt_of_le_of_ne ht.le
      (fun eq => ht.ne (Subrepresentation.toSubmodule_injective eq))
    exact (Submodule.finrank_lt_finrank_of_lt l).not_ge
      (e ▸ Nat.find_min' ex (m := finrank ℂ T.toSubmodule) ⟨T,ne,rfl⟩)
  let P := U.toSubmodule
  have n : P ≠ ⊥ := fun b => hU (Subrepresentation.toSubmodule_injective b)
  obtain ⟨Q,d⟩ := Submodule.exists_isCompl P
  have h : ∀ g, ∀ v ∈ P, ρ g v ∈ P := fun g _ hv => U.apply_mem_toSubmodule g hv
  refine ⟨P,Q,d,h,n,fun b => n (eq_bot_of_isCompl_top (b ▸ d)),?_⟩
  have k : inside d ρ h = U.toRepresentation :=
    MonoidHom.ext fun g => LinearMap.ext fun v => Subtype.ext (inc d ρ h g v)
  rw [k]
  exact Constituent.irreducible_of_atom a

theorem simple_restriction (i : B →* A) [i.range.Normal] (s : ρ.IsIrreducible) :
    (pull ρ i).IsSemisimpleRepresentation := by
  have ss : ρ.IsSemisimpleRepresentation := by
    constructor
    intro U
    rcases eq_bot_or_eq_top U with rfl|rfl
    · exact ⟨_,isCompl_bot_top⟩
    exact ⟨_,isCompl_top_bot⟩
  have eq : Set.range (pull ρ i) = Set.range (ρ.comp i.range.subtype) := by
    ext T
    exact ⟨fun ⟨g,e⟩ => ⟨⟨_,g,rfl⟩,e⟩,fun ⟨⟨_,g,rfl⟩,e⟩ => ⟨g,e⟩⟩
  rw [semisimple_iff_trace_separates,eq,← semisimple_iff_trace_separates]
  exact Boundary.normal_restriction _ _ ss

theorem block_character {P Q : Submodule ℂ V} (d : IsCompl P Q) (ρ : Representation ℂ A V)
    (h : ∀ g, ∀ v ∈ P, ρ g v ∈ P) (a : A) :
    character ρ a = character (inside d ρ h) a + character (outside d ρ h) a :=
  (block_trace d ρ a).symm

variable [TopologicalSpace A] [NormedField L] {κ : ℂ →+* L} {S : Set A}

/-- Simple arithmetic systems have the same sign of weight at all
marked points. The degrees of these points may be different. -/
def SameSign (κ : ℂ →+* L) (S : Set A) : Prop :=
  ∀ {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {σ : Representation ℂ A W}, PlaceContinuous κ σ → σ.IsIrreducible →
    (∀ x ∈ S, Below σ x) ∨ (∀ x ∈ S, Lower σ x ∧
      (PureAt σ x → ∀ y ∈ S, PureAt σ y))

theorem SameSign.pure (h : SameSign κ S) (c : PlaceContinuous κ ρ) (s : ρ.IsIrreducible)
    {a : A} (m : a ∈ S) (p : PureAt ρ a) : ∀ y ∈ S, PureAt ρ y := by
  rcases h c s with l|r
  · have : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ A) ρ.asModule
    obtain ⟨z,hz⟩ := End.exists_eigenvalue (ρ a)
    have f := (root_iff _ _).mpr hz
    exact ((l a m z f).ne (p z f)).elim
  exact (r a m).2 p

end CatLib.Frobenius.External.Companion.Weights
