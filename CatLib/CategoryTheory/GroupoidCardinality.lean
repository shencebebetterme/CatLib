/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, R578.
-/
module

public import CatLib.GroupTheory.OrbitMass
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.CategoryTheory.Conj
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

/-! # Groupoid cardinality

The rational mass of a groupoid sums the reciprocal automorphism orders over isomorphism
classes. The orbit formula works also for infinite sets of classes, with the conventions
of `finsum` and `Nat.card`.
-/

open CategoryTheory

namespace CatLib

variable (C : Type*) [Category C]

/-- Mass associated to one connected component of a category core. -/
noncomputable def groupoidMass : Quotient (isIsomorphicSetoid C) → ℚ :=
  Quotient.lift (fun P => 1 / (Nat.card (Aut P) : ℚ))
    (fun _ _ (h : IsIsomorphic _ _) => h.elim fun e =>
      congrArg (fun n : ℕ => 1 / (n : ℚ)) (Nat.card_congr e.conjAut.toEquiv))

/-- Cardinality of the core of a category, with each component weighted by inverse automorphism order. -/
noncomputable def groupoidCardinality : ℚ :=
  ∑ᶠ c, groupoidMass C c

variable {C}

/-- A change of presentation by an equivalence preserves groupoid cardinality. -/
theorem groupoidCardinality_congr {D : Type*} [Category D] (e : C ≌ D) :
    groupoidCardinality C = groupoidCardinality D := by
  let φ : Quotient (isIsomorphicSetoid C) ≃ Quotient (isIsomorphicSetoid D) :=
    { toFun := Quotient.map e.functor.obj fun _ _ h => h.map e.functor.mapIso
      invFun := Quotient.map e.inverse.obj fun _ _ h => h.map e.inverse.mapIso
      left_inv := fun c => Quotient.inductionOn c fun X =>
        Quotient.sound ⟨(e.unitIso.app X).symm⟩
      right_inv := fun c => Quotient.inductionOn c fun Y =>
        Quotient.sound ⟨e.counitIso.app Y⟩ }
  refine finsum_eq_of_bijective φ φ.bijective fun c => ?_
  refine Quotient.inductionOn c fun X => ?_
  exact congrArg (fun n : ℕ => 1 / (n : ℚ))
    (Nat.card_congr (e.fullyFaithfulFunctor.autMulEquivOfFullyFaithful X).toEquiv)

/-- An orbit description of components identifying automorphism and stabilizer orders
computes the groupoid cardinality. The choice of a point in each orbit need not be canonical. -/
theorem groupoidCardinality_eq_of_orbitEquiv {G H : Type*} [Group G] [Finite G] [MulAction G H]
    (e : Quotient (isIsomorphicSetoid C) ≃ MulAction.orbitRel.Quotient G H)
    (f : C → H) (hf : ∀ P, e (Quotient.mk _ P) = Quotient.mk'' (f P))
    (ha : ∀ P, Nat.card (Aut P) = Nat.card (MulAction.stabilizer G (f P))) :
    groupoidCardinality C = (Nat.card H : ℚ) / (Nat.card G : ℚ) := by
  let φ : MulAction.orbitRel.Quotient G H → H := fun ω => f (e.symm ω).out
  have hφ : Function.LeftInverse Quotient.mk'' φ := by
    intro ω
    dsimp [φ]
    rw [← hf, Quotient.out_eq, e.apply_symm_apply]
  rw [← MulAction.finsum_orbit_inv_card_stabilizer G H ℚ φ hφ]
  refine finsum_eq_of_bijective e e.bijective fun c => ?_
  change groupoidMass C c = 1 / (Nat.card (MulAction.stabilizer G (f (e.symm (e c)).out)) : ℚ)
  rw [e.symm_apply_apply, ← ha]
  exact congrArg (groupoidMass C) (Quotient.out_eq c).symm

end CatLib
