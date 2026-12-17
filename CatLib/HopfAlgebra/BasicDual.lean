/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:30:02 +08:00
-/
module

public import CatLib.HopfAlgebra.PointedCoradical
public import CatLib.HopfAlgebra.PointedDual

/-! # The dual algebra of a pointed coalgebra (EGNO 1.9.14)

Evaluation at grouplikes detects the quotient by the Jacobson radical. The
forward direction holds over an arbitrary field. For the converse the base
field is algebraically closed, as in EGNO.
-/

@[expose] public section
namespace CatLib
open WithConv

/-- Commutativity of the semisimple quotient, in terms of commutators. -/
theorem commutative_jacobson_quotient_iff (A : Type*) [Ring A] :
    IsMulCommutative (A ⧸ Ring.jacobson A) ↔ ∀ a b : A, a * b - b * a ∈ Ring.jacobson A := by
  rw [isMulCommutative_iff]
  constructor
  · intro h a b
    rw [← Ideal.Quotient.eq, map_mul, map_mul]
    exact h _ _
  · intro h a b
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_mul, ← map_mul, Ideal.Quotient.eq]
    exact h x y

variable {k C : Type*} [Field k] [AddCommGroup C] [Module k C] [Coalgebra k C]
local notation "A" => WithConv (C →ₗ[k] k)

attribute [local instance] Coradical.regularModule Coradical.regularTower

theorem IsPointedCoalgebra.commutative_mod_jacobson (h : IsPointedCoalgebra k C) :
    IsMulCommutative (A ⧸ Ring.jacobson A) := by
  apply (commutative_jacobson_quotient_iff _).mpr
  intro a b
  apply h.mem_jacobson_of_vanishes_on_groupLike
  intro g
  change (a * b).ofConv g.val - (b * a).ofConv g.val = 0
  rw [← Coradical.eval_smul, ← Coradical.eval_smul, convDual_smul_groupLike,
    convDual_smul_groupLike, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]

/-- The criterion of EGNO 1.9.14 holds even for an infinite-dimensional coalgebra. -/
theorem isPointedCoalgebra_iff_commutative_mod_jacobson (k C : Type*) [Field k]
    [IsAlgClosed k] [AddCommGroup C] [Module k C] [Coalgebra k C] :
    IsPointedCoalgebra k C ↔
      IsMulCommutative (WithConv (C →ₗ[k] k) ⧸ Ring.jacobson (WithConv (C →ₗ[k] k))) :=
  ⟨IsPointedCoalgebra.commutative_mod_jacobson, fun h =>
    isPointedCoalgebra_of_commutative_mod_jacobson ((commutative_jacobson_quotient_iff _).mp h)⟩

end CatLib
