/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 11:38:16 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DiagonalActions
public import CatLib.FusionCategory.Frobenius.MarkedOpen

/-! # Recovering a quotient of the geometric Galois group from monodromy -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Arrangement

namespace Diagonal

open MvPolynomial Submodule

variable {n : ℕ} {k K R S : Type} [Field k] [Field K] [Algebra k K]
    [CommRing R] [CommRing S] {x : Fin n → K}

open CatLib.Frobenius.External.Companion.Specialization.Witt WittVector
attribute [local instance] witt_zero

variable {p m : ℕ} [Fact p.Prime] [CharP k p] [CharP K p] [PerfectRing k p] [PerfectRing K p]
variable {H : Subgroup (Equiv.Perm (Fin n))} {h : AlgebraicIndependent k x} {hn : (n:k) ≠ 0}
    {L : IntermediateField k K} {y : Form n → Kˣ} {Y : Form n → (W p K)ˣ}
    {f : ∀ i, Flag k (values (units h hn)) i n}
variable [Algebra.IsAlgebraic (fieldOf k (units h hn)) K]
    [Algebra (fieldOf k (units h hn)) L] [IsScalarTower (fieldOf k (units h hn)) L K]
    [FiniteDimensional (fieldOf k (units h hn)) L] [IsGalois (fieldOf k (units h hn)) L]
    [IsAlgClosed K] [IsAlgClosed k]
    (A : Layer m (units h hn) y L f) (B : LiftData k m (units h hn) y (forms p h hn) Y)

variable {Q : Type} [Group Q] {π : group k x H →* Q}

def Through (L : IntermediateField k K) (π : group k x H →* Q) : Prop :=
  ∀ g : group k x H, (∀ z ∈ L, g.val z = z) → π g = 1

theorem project_group (U : A.Algebraized B) (st : Invariant x H L)
    (through : Through L π) (sur : Surjective π) :
    ∃ q : (stable A B st).action.range →* Q,
      Surjective q ∧ ∀ g, q ((stable A B st).action.rangeRestrict g) = π g := by
  let a := (stable A B st).action
  have le : a.rangeRestrict.ker ≤ π.ker :=
    fun g u => through g ((action_kernel A B st U _).mp (congrArg Subtype.val
      (show a.rangeRestrict g = 1 from u)))
  let q := a.rangeRestrict.liftOfSurjective a.rangeRestrict_surjective ⟨π,le⟩
  have e (g) : q (a.rangeRestrict g) = π g := by simp [q]
  refine ⟨q,?_,e⟩
  intro y
  obtain ⟨g,rfl⟩ := sur y
  exact ⟨_,e g⟩

variable [Algebra (W p k) ℂ]

theorem marked_monodromy (U : A.Algebraized B) (st : Invariant x H L)
    (full : Full k x H) (through : Through L π) (sur : Surjective π)
    (P : Realized m (embed p k K) (coords p x)
      (lift p (action (fieldOf k (units h hn)))) (openBase (embed p k K) (weight (forms p h hn)))
      (A.total B)) (b : Colored H) :
    let _ := scalarTower P.params P.layer.le
    ∃ (q : (stable A B st).action.range →* Q)
      (φ : Point (W p k) (A.total B))
      (act : (FundamentalGroup (Colored H) b)ᵐᵒᵖ →* (stable A B st).action.range),
      Surjective q ∧ (∀ g, q ((stable A B st).action.rangeRestrict g) = π g) ∧
      Point.Monodromy (forget H ∘ P.project) φ act := by
  obtain ⟨q,s,e⟩ := project_group A B U st through sur
  obtain ⟨φ,act,h⟩ := (labels full (stable A B st) P).monodromy (marking H) A.pos b
  exact ⟨q,φ,act,s,e,h⟩

end Diagonal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
