/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 13:48:38 +08:00
-/
module

public import CatLib.Algebra.Cosimplicial.Tangent.Orbits
public import CatLib.Algebra.Cosimplicial.Tangent.HComparison


/-! # Equivariance of the comparison on additive cohomology

A change of coordinates transports the stabilizer action, and hence also
the unbased (set-theoretic) fibre, even in the last nonabelian degree.
-/

@[expose] public section
noncomputable section
namespace CatLib.Cosimplicial.Tangent
open CategoryTheory SimplexCategory Simplicial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {R : Type*} [CommRing R]

namespace AlgebraIso

variable {E : CosimplicialObject (AlgCat.{u} R)} {B : CosimplicialObject (AlgCat.{v} R)}
  (e : AlgebraIso E B) {m n l : ℕ}
  (h : CommutativeTo n E) (k : CommutativeTo l B) (t : m ≤ n) (s : m ≤ l)

def stabilizer : Stabilizer h t ≃* Stabilizer k s where
  toEquiv := Equiv.subtypeEquiv (e.group.app _).toEquiv fun x => (e.group.cycle_iff x).symm
  map_mul' x y := Subtype.ext (map_mul (e.group.app _) x.val y.val)

theorem diagonal_map (c : Stabilizer h t) :
    diagonal k s (e.stabilizer h k t s c) = e.group.app _ (diagonal h t c) :=
  e.group.product_eq (evens m) c.val

theorem onCycles_map (c : Stabilizer h t) (x : Z E (m+1)) :
    e.cycles (m+1) (onCycles h t c x) =
      onCycles k s (e.stabilizer h k t s c) (e.cycles (m+1) x) := by
  apply Subtype.ext
  rw [cycles_val, onCycles_apply, onCycles_apply, e.diagonal_map, cycles_val]
  let a : (E.obj ⦋m+1⦌)ˣ := diagonal h t c
  change e.app _ (a.val * x.val * a.inv) = _
  rw [map_mul, map_mul]
  rfl

theorem equivariant (c : Stabilizer h t) (x : H E (m+1)) :
    e.cohomology (m+1) (residual h t c x) =
      residual k s (e.stabilizer h k t s c) (e.cohomology (m+1) x) := by
  obtain ⟨b,rfl⟩ := cls_surjective E _ x
  rw [residual_cls, cohomology_cls, cohomology_cls, residual_cls, e.onCycles_map]

theorem same_fibre (x y : H E (m+1)) :
    compare k s (e.cohomology _ x) = compare k s (e.cohomology _ y) ↔
      compare h t x = compare h t y := by
  rw [compare_eq, compare_eq, (e.stabilizer h k t s).surjective.exists]
  exact exists_congr fun c => by rw [← e.equivariant, (e.cohomology _).injective.eq_iff]

def fibre : Fibre h t ≃ Fibre k s :=
  (fibreEquiv h t).symm.trans <| (Quotient.congr (e.cohomology _).toEquiv fun x y => by
    rw [orbit_iff, orbit_iff]
    exact (e.same_fibre h k t s x y).symm).trans (fibreEquiv k s)

theorem fibre_compare (x : H E (m+1)) :
    e.fibre h k t s (compare h t x) = compare k s (e.cohomology _ x) := by
  rw [fibre, Equiv.trans_apply, ← fibreEquiv_apply, Equiv.symm_apply_apply]
  rfl

end AlgebraIso

end CatLib.Cosimplicial.Tangent
