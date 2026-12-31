/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 14:52:35 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ClosedPencils

/-! # Both factors have bounded orders on a Witt lift -/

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
variable [Algebra (W p k) ℂ] (U : A.Algebraized B)
    (P : Realized m (embed p k K) (coords p x)
      (lift p (action (fieldOf k (units h hn)))) (openBase (embed p k K) (weight (forms p h hn)))
      (A.total B))


open CatLib.PlaneConfiguration Travel ColoredBraid Sphere
variable {ι : Type*} {w : Fin n → ι} {D : Type} [Group D] {t : stabilizer w →* D}

include U P in
theorem layer_orders (st : Invariant x (colorPerm w) L) (full : Full k x (colorPerm w))
    (pos : 0 < n) (large : n < p) (kill : ∀ b ∈ twists (stabilizer w), t b ^ m = 1) :
    let lab := labels full (stable A B st) P
    ∀ M : Refinement p lab A.pos t, M.Controlled pos := by
  obtain ⟨V,sc,zero⟩ := Shrinking.valuation p (WittVector.irreducible p (k := k)).not_isUnit
  let lab := labels full (stable A B st) P
  let _ := scalarTower P.params P.layer.le
  let _ := lab.scalar.action
  let J := (stable A B st).action.range
  obtain ⟨_,along⟩ := lab.recorded (marking _) A.pos (MonoidHom.id J) (fun a => ⟨a,rfl⟩)
  intro _ _
  refine ⟨Orders.of_twists pos (good_origin (Fact.out : p.Prime) zero large) ?_,
    view_orders pos t kill⟩
  intro b γ Z d
  obtain ⟨⟨_,g,rfl⟩,ends,pow⟩ := along γ
  obtain ⟨j,prio⟩ := priority Z
  have atPoint := specializes A B U P prio sc zero d (g := g) ends
  apply pow
  let a := ordered h hn g (colorPerm w)
  change (stable A B st).action.rangeRestrict a ^ m = 1
  rw [← map_pow]
  apply Subtype.ext
  apply (action_kernel A B st U _).mpr
  rw [show a ^ m = ordered h hn (g^m) (colorPerm w) from ordered_power g m]
  exact A.power atPoint

end Diagonal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
