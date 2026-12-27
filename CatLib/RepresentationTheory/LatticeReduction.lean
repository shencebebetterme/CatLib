/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:32:52 +08:00
-/
module

public import CatLib.CommutativeAlgebra.SemilocalBasis
public import CatLib.RepresentationTheory.OrbitLattice
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic

/-! # Finite reductions of integral representations

The representation need only preserve a full lattice over a Dedekind
domain with finite quotients. No global basis for that lattice is needed.
-/

@[expose] public section

open Module Submodule
namespace MonoidHom
variable {G K R V : Type*} [Group G] [Field K] [CommRing R] [IsDedekindDomain R]
    [Ring.HasFiniteQuotients R] [Algebra R K] [IsFractionRing R K]
    [AddCommGroup V] [Module K V] [Module R V] [IsScalarTower R K V]
    (ρ : G →* (V ≃ₗ[K] V))

/-- The projection determines an action on the finite quotient, and the
module has a basis indexed by the dimension of the ambient space. -/
def HasFiniteReduction (L : Submodule R V) (I : Ideal R) : Prop :=
    let Q := L ⧸ I • (⊤ : Submodule R L)
    Finite (R ⧸ I) ∧ Finite Q ∧ (I.IsPrime → IsField (R ⧸ I)) ∧
    Nonempty (Basis (Fin (finrank K V)) (R ⧸ I) Q) ∧
    (I ≠ ⊤ → finrank (R ⧸ I) Q = finrank K V) ∧
    ∃! σ : G →* (Q ≃ₗ[R ⧸ I] Q),
      ∀ (g : G) (x y : L), ρ g (x : V) = (y : V) →
        σ g (Submodule.Quotient.mk x) = Submodule.Quotient.mk y

/-- The reduced module is finite and free of the expected rank. There
is a unique action for which reduction is equivariant. -/
theorem finite_reduction {L : Submodule R V} [IsLattice K L]
    (hs : ∀ g, ρ g '' (L : Set V) = L) (I : Ideal R) (hi : I ≠ ⊥) :
    ρ.HasFiniteReduction L I := by
  have hf := Ring.HasFiniteQuotients.finiteQuotient hi
  obtain ⟨b⟩ := IsLattice.basis_modIdeal K L I
  refine ⟨hf, Module.finite_quotient_smul_top I, fun hp => Finite.isField_of_domain _,
    ⟨b⟩, ?_, (ρ.onLattice hs).modIdeal I, ?_, ?_⟩
  · intro h
    have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr h
    rw [finrank_eq_card_basis b, Fintype.card_fin]
  · exact fun g _ _ h => ρ.onLattice_modIdeal_mk hs I g h
  · intro σ hσ
    exact modIdeal_unique _ I σ fun g x => hσ g x _ rfl

end MonoidHom
