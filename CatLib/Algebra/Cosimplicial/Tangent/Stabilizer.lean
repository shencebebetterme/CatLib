/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 10:48:45 +08:00
-/
module

public import CatLib.Algebra.Cosimplicial.Tangent.Space


/-! # The undeformed stabilizer acting on infinitesimal cocycles

A gauge between deformations reducing to 1 reduces to a cocycle. Its
constant lift acts by conjugation by either product of its faces.
-/

@[expose] public section
noncomputable section
namespace CatLib.Cosimplicial.Tangent
open CategoryTheory SimplexCategory Simplicial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {R : Type*} [CommRing R]

variable {E : CosimplicialObject (AlgCat.{u} R)} {m n : ℕ}
  (h : CommutativeTo n E) (t : m ≤ n)

/-- The stabilizer at the identity cochain. -/
abbrev Stabilizer := cycles (CommutativeTo.units h) t

variable (E) in
/-- The adjoint action of a unit on its algebra. -/
def adjoint {I : SimplexCategory} (a : (E.obj I)ˣ) : Module.End R (E.obj I) where
  toFun x := a.val * x * (a⁻¹).val
  map_add' x y := by rw [mul_add, add_mul]
  map_smul' r x := by rw [RingHom.id_apply, mul_smul_comm, smul_mul_assoc]

variable (E) in
theorem adjoint_exp {I : SimplexCategory} (a : (E.obj I)ˣ) (x : E.obj I) :
    exp E (adjoint E a x) =
      (lift E).app I a * exp E x * ((lift E).app I a)⁻¹ := by
  rw [conjugate, mul_inv_cancel_right]
  rfl

/-- The common face product. -/
def diagonal : Stabilizer h t →* (units E).obj ⦋m+1⦌ :=
  (evenHom (CommutativeTo.units h) t).comp (Stabilizer h t).subtype

theorem even_diagonal (c : Stabilizer h t) :
    product (units E) (evens m) c.val = diagonal h t c := rfl

theorem odd_diagonal (c : Stabilizer h t) :
    product (units E) (odds m) c.val = diagonal h t c := c.property.symm

theorem act_by_lift (c : Stabilizer h t) (x : E.obj ⦋m+1⦌) :
    product (units (extend E)) (evens m) ((lift E).app _ c.val) * exp E x =
      exp E (adjoint E (diagonal h t c) x) *
        product (units (extend E)) (odds m) ((lift E).app _ c.val) := by
  rw [← map_product, ← map_product, even_diagonal h t, odd_diagonal h t]
  exact conjugate E (diagonal h t c) x

/-- Linear action on cocycles. -/
def onCycles (c : Stabilizer h t) : Module.End R (Z E (m+1)) :=
  ((adjoint E (diagonal h t c)).comp (Z E (m+1)).subtype).codRestrict _ fun x => by
    apply (cycle_exp E _).mp
    exact gauge_cycle (CommutativeTo.units (extend_commutative E h)) t
      ((cycle_exp E x.val).mpr x.property) ⟨_,act_by_lift h t c x.val⟩

theorem onCycles_apply (c : Stabilizer h t) (x : Z E (m+1)) :
    (onCycles h t c x).val = adjoint E (diagonal h t c) x.val := rfl

variable (E) in
theorem reduces_to_cycle {a b : Infinitesimal E (m+1)} {c : (units (extend E)).obj ⦋m⦌}
    (e : product (units (extend E)) (evens m) c * a.val =
      b.val * product (units (extend E)) (odds m) c) : Cycle (units E) ((reduce E).app _ c) := by
  have k := congrArg ((reduce E).app _) e
  rwa [map_mul, map_mul, map_product, map_product, a.property.2, b.property.2, mul_one, one_mul] at k

include h in
theorem unitBound : GroupCommutativeTo n (units (extend E)) :=
  CommutativeTo.units (extend_commutative E h)

theorem even_lift (c : Stabilizer h t) :
    evenHom (unitBound h) t ((lift E).app _ c.val) =
      (lift E).app _ (diagonal h t c) := (map_product (lift E) _ _).symm

theorem odd_lift (c : Stabilizer h t) :
    oddHom (unitBound h) t ((lift E).app _ c.val) =
      (lift E).app _ (diagonal h t c) :=
  (map_product (lift E) (odds m) _).symm.trans (congrArg _ (odd_diagonal h t c))

theorem exp_d (z : E.obj ⦋m⦌) :
    exp E (d E m z) = evenHom (unitBound h) t (exp E z) *
      (oddHom (unitBound h) t (exp E z))⁻¹ := by
  rw [d_eq, sub_eq_add_neg, exp_add, exp_neg, ← product_exp, ← product_exp]
  rfl

/-- The stabilizer carries coboundaries to coboundaries. -/
theorem adjoint_d (c : Stabilizer h t) (z : E.obj ⦋m⦌) :
    adjoint E (diagonal h t c) (d E m z) = d E m (adjoint E c.val z) := by
  apply exp_injective E
  rw [adjoint_exp, exp_d h t, exp_d h t, adjoint_exp, map_mul, map_mul, map_inv, map_mul, map_mul,
    map_inv, even_lift, odd_lift, mul_inv_rev, mul_inv_rev, inv_inv]
  simp only [mul_assoc, inv_mul_cancel_left]

end CatLib.Cosimplicial.Tangent
