/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.HopfAlgebra.Quantum.HighestWeight.TensorCharacter
public import CatLib.HopfAlgebra.Quantum.Reducibility.Semisimple

/-! # Decomposition into ordinary highest-weight summands

The decomposition and the Weyl character identity use the same list of
dominant weights, with repeats recording multiplicities.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup

open ModuleRep ModuleRep.Action Hopf
open scoped TensorProduct
variable {I k V W : Type*} [Field k] {D : Datum k I}
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

section Transfer

variable {Λ : Type*} [AddCommGroup Λ] {R : LatticeDatum D Λ}
  [Module R.AlgebraOf V] [IsScalarTower k R.AlgebraOf V]
  [Module R.AlgebraOf W] [IsScalarTower k R.AlgebraOf W]

theorem IsTypeOne.of_surjective (h : IsTypeOne R V)
    (f : V →ₗ[R.AlgebraOf] W) (hf : Function.Surjective f) : IsTypeOne R W := by
  unfold IsTypeOne at *
  rw [eq_top_iff, ← LinearMap.range_eq_top.mpr
    (show Function.Surjective (f.restrictScalars k) from hf),
    ← Submodule.map_top, ← h, Submodule.map_span]
  apply Submodule.span_mono
  rintro _ ⟨v, ⟨wt, hwt, hv⟩, rfl⟩
  exact ⟨wt, hwt, map_mem_weightSpace f hv⟩

end Transfer

/-- Going from the lattice presentation to the original presentation and
back gives the original module. -/
def rootActionPullbackEquiv (D : Datum k I) (M : Type*) [AddCommGroup M] [Module k M]
    [Module D.rootLattice.AlgebraOf M] [IsScalarTower k D.rootLattice.AlgebraOf M] :
    M ≃ₗ[D.rootLattice.AlgebraOf]
      Action (rootAction D (Algebra.lsmul k k (pullback (rootLatticeEquiv D) M))) := by
  let e := rootLatticeEquiv D
  let f := (identify e M).trans (Action.of (rootAction D (Algebra.lsmul k k (pullback e M))))
  refine { f.toAddEquiv with map_smul' := ?_ }
  intro a v
  change f (a • v) = a • f v
  have h : a • f v = f (e (e.symm a) • v) := rfl
  rw [h, AlgEquiv.apply_symm_apply]

theorem typeOne_action_iff {ρ : U D →ₐ[k] Module.End k V} :
    D.IsTypeOneModule (Action ρ) ↔ IsTypeOne D.rootLattice (Action (rootAction D ρ)) :=
  typeOne_iff_rootLattice D (Action ρ)

theorem typeOne_highestSimple [Fintype I] (D : Datum k I) (x : I → ℤ) :
    D.IsTypeOneModule (Action (A := U D) (Algebra.lsmul k k (highestSimple D x))) := by
  classical
  let e := rootActionPullbackEquiv D (SimpleModule D.rootLattice (D.weight x))
  exact typeOne_action_iff.mpr ((isTypeOne_simpleModule x).of_surjective e.toLinearMap e.surjective)

variable [Fintype I]

theorem rootCharacter_highestSimple (hD : D.IsFiniteType) (hq : ¬ IsOfFinOrder D.q)
    {x : I → ℤ} (hx : 0 ≤ x) :
    rootCharacter D (Algebra.lsmul k k (highestSimple D x)) =
      AddMonoidAlgebra.mapDomain D.weight (D.weylCharacter x) := by
  classical
  exact (character_congr (rootActionPullbackEquiv D _).symm).trans
    (character_simpleModule hD (D.generic_powers hq) hx)

variable [IsAlgClosed k]

/-- Every finite-dimensional type-one representation is a direct sum of
ordinary highest-weight modules. The same decomposition computes its character. -/
theorem exists_pi_highestSimple [FiniteDimensional k V]
    {ρ : U D →ₐ[k] Module.End k V} (h₂ : (2 : k) ≠ 0)
    (hD : D.IsFiniteType) (hq : ¬ IsOfFinOrder D.q)
    (hρ : D.IsTypeOneModule (Action ρ)) :
    ∃ (n : ℕ) (z : Fin n → I → ℤ), (∀ j, 0 ≤ z j) ∧
      (∃ f : V ≃ₗ[k] ((j : Fin n) → highestSimple D (z j)),
        IsRepHom ρ (Algebra.lsmul k k ((j : Fin n) → highestSimple D (z j))) f.toLinearMap) ∧
      rootCharacter D ρ = ∑ j, AddMonoidAlgebra.mapDomain D.weight (D.weylCharacter (z j)) := by
  classical
  let R := D.rootLattice
  have hfin := Module.Finite.equiv (Action.of (rootAction D ρ))
  have hss : IsSemisimpleModule R.AlgebraOf (Action (rootAction D ρ)) :=
    LatticeDatum.isSemisimpleModule_of_finiteDimensional h₂ hD (D.generic_powers hq)
      D.closure_range_root
  obtain ⟨n, z, hz, ⟨e⟩⟩ := exists_equiv_pi_simpleModule hD (D.generic_powers hq)
    (typeOne_action_iff.mp hρ)
  refine ⟨n, z, hz, ?_, ?_⟩
  · let g := LinearEquiv.piCongrRight fun j =>
      identify (rootLatticeEquiv D) (SimpleModule D.rootLattice (D.weight (z j)))
    let f := (Action.of (rootAction D ρ)).trans ((e.restrictScalars k).trans g)
    refine ⟨f, fun a => LinearMap.ext fun v => ?_⟩
    have h : Action.of (rootAction D ρ) (ρ a v) =
        rootLatticeEquiv D a • Action.of (rootAction D ρ) v := by
      rw [Action.smul_of, rootAction, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
        AlgEquiv.symm_apply_apply]
    change g (e (Action.of (rootAction D ρ) (ρ a v))) =
      a • g (e (Action.of (rootAction D ρ) v))
    rw [h, map_smul]
    rfl
  · have hf : ∀ j, FiniteDimensional k (SimpleModule D.rootLattice (D.weight (z j))) :=
      fun j => finiteDimensional_simpleModule hD (D.generic_powers hq) (hz j)
    unfold rootCharacter
    rw [character_congr e, character_pi _ (D.generic_powers hq)]
    exact Finset.sum_congr rfl fun j _ => character_simpleModule hD (D.generic_powers hq) (hz j)

/-- Tensor products of finite-dimensional simples, with their Weyl character identity. -/
theorem exists_tensorRep_highestSimple_equiv (h₂ : (2 : k) ≠ 0) (hD : D.IsFiniteType)
    (hq : ¬ IsOfFinOrder D.q) {x y : I → ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∃ (n : ℕ) (z : Fin n → I → ℤ), (∀ j, 0 ≤ z j) ∧
      (∃ f : (highestSimple D x ⊗[k] highestSimple D y) ≃ₗ[k]
          ((j : Fin n) → highestSimple D (z j)),
        IsRepHom (A := U D) (tensorRep (Algebra.lsmul k k (highestSimple D x))
          (Algebra.lsmul k k (highestSimple D y)))
          (Algebra.lsmul k k ((j : Fin n) → highestSimple D (z j))) f.toLinearMap) ∧
      D.weylCharacter x * D.weylCharacter y = ∑ j, D.weylCharacter (z j) := by
  have hfx := highestSimple_finite hD hq hx
  have hfy := highestSimple_finite hD hq hy
  have htx := typeOne_highestSimple D x
  have hty := typeOne_highestSimple D y
  obtain ⟨n, z, hz, hf, hc⟩ := exists_pi_highestSimple h₂ hD hq (isTypeOne_tensorRep htx hty)
  refine ⟨n, z, hz, hf, ?_⟩
  rw [rootCharacter_tensorRep hq htx hty, rootCharacter_highestSimple hD hq hx,
    rootCharacter_highestSimple hD hq hy] at hc
  let φ := AddMonoidAlgebra.mapDomainNonUnitalRingHom ℤ
    (⟨D.weight, D.weight_add⟩ : AddHom (I → ℤ) ((I →₀ ℤ) →+ ℤ))
  have h : φ (D.weylCharacter x * D.weylCharacter y) = φ (∑ j, D.weylCharacter (z j)) := by
    rw [map_sum, map_mul]
    exact hc
  exact AddMonoidAlgebra.mapDomain_injective D.weight_injective h

end CatLib.QuantumGroup
