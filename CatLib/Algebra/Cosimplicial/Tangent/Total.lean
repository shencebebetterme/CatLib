/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 10:57:44 +08:00
-/
module

public import CatLib.Algebra.Cosimplicial.Tangent.Graded
public import CatLib.Algebra.Cosimplicial.Tangent.Homogeneous


/-! # The direct sums of cochains and cohomology

The embeddings of the homogeneous pieces take the block product to
multiplication in the direct sum algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.Cosimplicial.Tangent
open CategoryTheory SimplexCategory Simplicial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {R : Type*} [CommRing R]

variable (E : CosimplicialObject (AlgCat.{u} R)) {m n k a b c : ℕ}

/-- Cochains with the block product. -/
def graded : Homogeneous.{u} R where
  part i := ModuleCat.of R (E.obj ⦋i⦌)
  unit := (1 : E.obj ⦋0⦌)
  mul e := cup E e
  left x := one_cup E x
  right x := cup_one E x
  assoc x y z := cup_assoc E rfl rfl _ rfl x y z

/-- The tangent cohomology algebra. -/
def cohomology : Homogeneous.{u} R where
  part := H E
  unit := unitH E
  mul e := cupH E e
  left x := one_cupH E x
  right x := cupH_one E x
  assoc x y z := cupH_assoc E rfl rfl _ rfl x y z

abbrev includeTerm (i : ℕ) : E.obj ⦋i⦌ →ₗ[R] (graded E).total := (graded E).inc i
abbrev includeClass (i : ℕ) : H E i →ₗ[R] (cohomology E).total := (cohomology E).inc i

theorem includeTerm_mul (e : m+n=k) (x : E.obj ⦋m⦌) (y : E.obj ⦋n⦌) :
    includeTerm E m x * includeTerm E n y = includeTerm E k (cup E e x y) :=
  (graded E).inc_mul e x y

theorem includeClass_mul (e : m+n=k) (x : H E m) (y : H E n) :
    includeClass E m x * includeClass E n y = includeClass E k (cupH E e x y) :=
  (cohomology E).inc_mul e x y

/-- Global differential of degree one. -/
def totalD : Module.End R (graded E).total :=
  DirectSum.toModule R ℕ _ (fun i => (includeTerm E (i+1)).comp (d E i))

/-- The parity operator. -/
def parity : Module.End R (graded E).total :=
  DirectSum.toModule R ℕ _ (fun i => (-1 : ℤ)^i • includeTerm E i)

@[simp] theorem totalD_term (x : E.obj ⦋m⦌) :
    totalD E (includeTerm E m x) = includeTerm E (m+1) (d E m x) :=
  by erw [totalD, includeTerm, Homogeneous.inc, DirectSum.toModule_lof]; rfl

@[simp] theorem parity_term (x : E.obj ⦋m⦌) :
    parity E (includeTerm E m x) = (-1 : ℤ)^m • includeTerm E m x :=
  by erw [parity, includeTerm, Homogeneous.inc, DirectSum.toModule_lof]; rfl

/-- Induction by finite sums of homogeneous cochains. -/
@[elab_as_elim] theorem induction {P : (graded E).total → Prop} (x : (graded E).total)
    (zero : P 0) (term : ∀ i (a : E.obj ⦋i⦌), P (includeTerm E i a))
    (add : ∀ x y, P x → P y → P (x+y)) : P x :=
  DirectSum.induction_on x zero term add

theorem totalD_square (x : (graded E).total) : totalD E (totalD E x) = 0 := by
  induction x using induction E with
  | zero => simp
  | term i a => rw [totalD_term, totalD_term, d_d, map_zero]
  | add x y hx hy => rw [map_add, map_add, hx, hy, zero_add]

theorem parity_involutive : Function.Involutive (parity E) := by
  intro x
  induction x using induction E with
  | zero => simp
  | term i a =>
    rw [parity_term, map_zsmul, parity_term, smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow,
      one_smul]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

theorem totalD_product (x y : (graded E).total) :
    totalD E (x*y) = totalD E x * y + parity E x * totalD E y := by
  induction x using induction E with
  | zero => simp
  | add a b ha hb =>
    rw [add_mul, map_add, ha, hb, map_add, map_add, add_mul, add_mul, add_add_add_comm]
  | term m a =>
    induction y using induction E with
    | zero => simp
    | add b c hb hc =>
      rw [mul_add, map_add, hb, hc, map_add, mul_add, mul_add, add_add_add_comm]
    | term n b =>
      rw [includeTerm_mul E rfl, totalD_term, leibniz E rfl (Nat.succ_add m n) rfl, map_add,
        map_zsmul, totalD_term, totalD_term, parity_term, smul_mul_assoc,
        includeTerm_mul E (Nat.succ_add m n), includeTerm_mul E rfl]
      rfl

theorem parity_mul (x y : (graded E).total) :
    parity E (x*y) = parity E x * parity E y := by
  induction x using induction E with
  | zero => simp
  | add a b ha hb => rw [add_mul, map_add, ha, hb, map_add, add_mul]
  | term m a =>
    induction y using induction E with
    | zero => simp
    | add b c hb hc => rw [mul_add, map_add, hb, hc, map_add, mul_add]
    | term n b =>
      rw [includeTerm_mul E rfl, parity_term, parity_term, parity_term, pow_add, smul_mul_assoc,
        mul_smul_comm, smul_smul, includeTerm_mul E rfl]

theorem parity_totalD (x : (graded E).total) :
    parity E (totalD E x) = -(totalD E (parity E x)) := by
  induction x using induction E with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add, neg_add]
  | term m a =>
    rw [totalD_term, parity_term, parity_term, map_zsmul, totalD_term, pow_succ, mul_neg_one,
      neg_smul]

end CatLib.Cosimplicial.Tangent
