/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:07:15 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.RootLattice
public import CatLib.HopfAlgebra.Quantum.TorusPivot

/-!
# Identification of the root-lattice presentation

For the root lattice, adjoining its torus adds no new generators or
relations. A finitely supported family of integers acts by the corresponding
monomial in the commuting units of the Drinfeld–Jimbo presentation.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup
variable {k I : Type*} [Field k] (D : Datum k I)

theorem torusUnit_comm (i j : I) : Commute (torusUnit D i) (torusUnit D j) :=
  Units.ext (torus D i j)

/-- The full root-lattice torus in the original quantum group. -/
def rootTorus (μ : I →₀ ℤ) : U D :=
  ↑(torusMonomial (torusUnit D) (torusUnit_comm D) μ)

theorem compatible_rootTorus :
    D.rootLattice.Compatible (AlgHom.id k (U D)) (rootTorus D) where
  zero := by simp [rootTorus]
  add μ ν := by rw [rootTorus, torusMonomial_add, Units.val_mul]; rfl
  root i := by simp [rootTorus, Datum.rootLattice, torusUnit]
  pos μ i := by
    have hx (j : I) : (torusUnit D j : U D) * E D i =
        (((D.q ^ D.d j) ^ ((1 : ℤ) * D.A j i) : kˣ) : k) • (E D i * torusUnit D j) := by
      rw [one_mul]
      exact K_mul_E D j i
    simpa only [one_mul, AlgHom.id_apply, Datum.rootLattice, weight, rootTorus] using torusMonomial_mul (torusUnit D) (torusUnit_comm D)
      D.toCartanDatum D.q i 1 (E D i) hx μ
  neg μ i := by
    have hx (j : I) : (torusUnit D j : U D) * F D i =
        (((D.q ^ D.d j) ^ ((-1 : ℤ) * D.A j i) : kˣ) : k) • (F D i * torusUnit D j) := by
      rw [neg_one_mul, zpow_neg, Units.val_inv_eq_inv_val]
      exact K_mul_F D j i
    simpa only [neg_one_mul, zpow_neg, Units.val_inv_eq_inv_val,
      AlgHom.id_apply, Datum.rootLattice, weight, rootTorus] using
      torusMonomial_mul (torusUnit D) (torusUnit_comm D) D.toCartanDatum D.q i (-1) (F D i) hx μ

@[simp] theorem ofRoot_rootTorus (μ : I →₀ ℤ) :
    D.rootLattice.ofRoot (rootTorus D μ) = D.rootLattice.toral μ := by
  have h := compatible_rootTorus D
  induction μ using Finsupp.induction_linear with
  | zero => rw [h.zero, map_one, LatticeDatum.toral_zero]
  | add μ ν hμ hν => rw [h.add, map_mul, hμ, hν, LatticeDatum.toral_add]
  | single i n =>
    have h1 : D.rootLattice.ofRoot (rootTorus D (Finsupp.single i 1)) =
        D.rootLattice.toral (Finsupp.single i 1) := by
      change D.rootLattice.ofRoot (rootTorus D (D.rootLattice.root i)) = _
      rw [h.root, AlgHom.id_apply, LatticeDatum.ofRoot_K]; rfl
    have h2 : D.rootLattice.ofRoot (rootTorus D (Finsupp.single i (-1))) =
        D.rootLattice.toral (Finsupp.single i (-1)) := by
      rw [rootTorus, torusMonomial_single, zpow_neg_one]
      rw [Finsupp.single_neg]
      exact D.rootLattice.ofRoot_Kinv i
    induction n with
    | zero => rw [Finsupp.single_zero, h.zero, map_one, LatticeDatum.toral_zero]
    | succ n ih => rw [Finsupp.single_add, h.add, map_mul, ih, h1, LatticeDatum.toral_add]
    | pred n ih =>
      rw [sub_eq_add_neg, Finsupp.single_add, h.add, map_mul, ih, h2, LatticeDatum.toral_add]

/-- The original presentation is the root-lattice case of the lattice construction. -/
def rootLatticeEquiv : U D ≃ₐ[k] D.rootLattice.AlgebraOf :=
  AlgEquiv.ofAlgHom D.rootLattice.ofRoot
    (D.rootLattice.lift (AlgHom.id k _) (rootTorus D) (compatible_rootTorus D))
    (by
      apply D.rootLattice.hom_ext
      · intro i; rw [AlgHom.comp_apply, LatticeDatum.lift_ofRoot]; rfl
      · intro μ; rw [AlgHom.comp_apply, LatticeDatum.lift_toral, ofRoot_rootTorus]; rfl)
    (D.rootLattice.lift_comp_ofRoot _ _ _)

@[simp] theorem rootLatticeEquiv_apply (x : U D) :
    rootLatticeEquiv D x = D.rootLattice.ofRoot x := rfl

@[simp] theorem rootLatticeEquiv_symm_toral (μ : I →₀ ℤ) :
    (rootLatticeEquiv D).symm (D.rootLattice.toral μ) = rootTorus D μ :=
  D.rootLattice.lift_toral _ _ _ _

end CatLib.QuantumGroup
