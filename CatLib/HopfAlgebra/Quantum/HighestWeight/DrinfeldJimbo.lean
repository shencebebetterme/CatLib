/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:25:02 +08:00
-/
module

public import CatLib.HopfAlgebra.ModuleRep.Transport
public import CatLib.HopfAlgebra.Quantum.HighestWeight.Classification

/-! # Classification of simple type-one modules of the Drinfeld–Jimbo algebra -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup

open ModuleRep.Action

variable {k I : Type*} [Field k] (D : Datum k I)
  (V : Type*) [AddCommGroup V] [Module k V] [Module (U D) V] [IsScalarTower k (U D) V]

/-- The type-one condition in terms of the original generators. -/
def Datum.IsTypeOneModule : Prop :=
  Submodule.span k {v : V | ∃ m : I → ℤ, ∀ i,
    K D i • v = weight (D.param i) (m i) • v} = ⊤

theorem typeOne_iff_rootLattice :
    D.IsTypeOneModule V ↔ IsTypeOne D.rootLattice (pullback (rootLatticeEquiv D).symm V) := by
  rw [isTypeOne_rootLattice_iff]
  let e := (rootLatticeEquiv D).symm
  have h : ∀ i, e (D.rootLattice.toral (Finsupp.single i 1)) = K D i := by
    intro i
    change e (D.rootLattice.toral (D.rootLattice.root i)) = _
    rw [← LatticeDatum.ofRoot_K, ← rootLatticeEquiv_apply]
    exact (rootLatticeEquiv D).symm_apply_apply _
  have eq : {v : pullback e V | ∃ m : I → ℤ, ∀ i,
      D.rootLattice.toral (Finsupp.single i 1) • v = ((D.q ^ ((D.d i : ℤ) * m i) : kˣ) : k) • v} =
      (identify e V) '' {v : V | ∃ m : I → ℤ, ∀ i, K D i • v = weight (D.param i) (m i) • v} := by
    ext v
    obtain ⟨x, rfl⟩ := (identify e V).surjective v
    simp only [Set.mem_image, exists_eq_right, Set.mem_ofPred_eq, smul_identify, h, ← map_smul, (identify e V).injective.eq_iff,
      weight, Datum.param, zpow_mul, zpow_natCast]
  rw [eq, ← LinearEquiv.coe_toLinearMap, Submodule.span_image,
    ← LinearEquiv.range (identify e V), ← Submodule.map_top,
    (Submodule.map_injective_of_injective (f := (identify e V).toLinearMap)
      (identify e V).injective).eq_iff]
  rfl

/-- The irreducible highest-weight module, in the original presentation. -/
abbrev highestSimple (x : I → ℤ) :=
  pullback (rootLatticeEquiv D) (SimpleModule D.rootLattice (D.weight x))

variable [Fintype I] {D}

omit [Fintype I] in
theorem Datum.generic_powers (hq : ¬ IsOfFinOrder D.q) :
    ∀ n : ℕ, n ≠ 0 → D.q ^ n ≠ 1 :=
  fun n hn h => hq (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, Nat.pos_of_ne_zero hn, h⟩)

theorem highestSimple_simple (hD : D.IsFiniteType) (hq : ¬ IsOfFinOrder D.q) (x : I → ℤ) :
    IsSimpleModule (U D) (highestSimple D x) :=
  (isSimpleModule_pullback_iff _ _).mpr <| isSimpleModule_simpleModule <|
    LatticeDatum.serreDatum_wt_ne_one (D.generic_powers hq) (LatticeDatum.separates_rootLattice D hD)

theorem highestSimple_finite (hD : D.IsFiniteType) (hq : ¬ IsOfFinOrder D.q)
    {x : I → ℤ} (hx : 0 ≤ x) : FiniteDimensional k (highestSimple D x) := by
  classical
  have := finiteDimensional_simpleModule hD (D.generic_powers hq) hx
  exact Module.Finite.equiv (identify (rootLatticeEquiv D) _)

/-- A simple finite-dimensional type-one representation has a unique dominant
integral highest weight. -/
theorem existsUnique_highestSimple [FiniteDimensional k V] [IsSimpleModule (U D) V]
    (hD : D.IsFiniteType) (hq : ¬ IsOfFinOrder D.q) (hV : D.IsTypeOneModule V) :
    ∃! x : I → ℤ, 0 ≤ x ∧ Nonempty (V ≃ₗ[U D] highestSimple D x) := by
  have := (isSimpleModule_pullback_iff (rootLatticeEquiv D).symm V).mpr ‹IsSimpleModule (U D) V›
  have := Module.Finite.equiv (identify (rootLatticeEquiv D).symm V)
  simp only [highestSimple, nonempty_equiv_pullback_iff]
  exact existsUnique_dominant_equiv_simpleModule hD (D.generic_powers hq)
    ((typeOne_iff_rootLattice D V).mp hV)

end CatLib.QuantumGroup
