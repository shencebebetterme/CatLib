/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:10:31 +08:00
-/
module

public import CatLib.GroupTheory.AbelianTraceCyclic
public import CatLib.LinearAlgebra.IntegralForm.PowerPairing

/-! # Matrices representing quadratic functions on chosen generators

The diagonal records the quadratic function and opposite off-diagonal
entries multiply to the polarization. Such a matrix exists for any
finite ordered tuple, even when the quadratic function on the original
group has no bicharacter representative.
-/

@[expose] public section
namespace CatLib.AbelianThreeCocycle
open Matrix Finset
variable {G H ι κ : Type*} [CommGroup G] [CommGroup H] {q : quadraticForms G H}
  {x : ι → G} {B : Matrix ι ι H}

/-- A matrix of weights for a chosen tuple. -/
structure RepresentsQuadratic (q : quadraticForms G H) (x : ι → G) (B : Matrix ι ι H) : Prop where
  diag (i : ι) : B i i = q.val (x i)
  sym (i j : ι) : B i j * B j i = bilinear q (x i) (x j)

theorem exists_representsQuadratic [LinearOrder ι] (q : quadraticForms G H) (x : ι → G) :
    ∃ B, RepresentsQuadratic q x B := by
  refine ⟨of fun i j => if i = j then q.val (x i) else
    if i < j then bilinear q (x i) (x j) else 1, ?_, ?_⟩
  · intro i; simp
  · intro i j
    rcases lt_trichotomy i j with h|rfl|h
    · simp [h, h.ne, h.ne', h.not_gt]
    · simp [bilinear_self]
    · have eq : bilinear q (x j) (x i) = bilinear q (x i) (x j) := by
        change polar _ _ _ = polar _ _ _
        simp only [polar, mul_comm]
      simp [h, h.ne, h.ne', h.not_gt, eq]

namespace RepresentsQuadratic
variable (hb : RepresentsQuadratic q x B)

include hb

/-- The product formula uses each polarization exactly once. -/
theorem prod (s : Finset ι) : q.val (∏ i ∈ s, x i) = ∏ i ∈ s, ∏ j ∈ s, B i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [quadratic_one]
  | insert i s hi ih =>
    simp only [prod_insert hi, quadratic_mul, map_prod, ih, ← hb.sym, hb.diag, prod_mul_distrib]
    ac_rfl

theorem powers (p : ι → ℤ) :
    RepresentsQuadratic q (fun i => x i ^ p i)
      (of fun i j => B i j ^ (p i * p j)) := by
  constructor
  · intro i
    rw [of_apply, hb.diag, quadratic_zpow]
  · intro i j
    rw [of_apply, of_apply, mul_comm (p j), ← mul_zpow, hb.sym, map_zpow,
      map_zpow, MonoidHom.zpow_apply, zpow_mul]

variable [Fintype ι]

/-- Substituting arbitrary monomials in the tuple transforms both slots. -/
theorem push (P : Matrix κ ι ℤ) :
    RepresentsQuadratic q (P.powerMap x) (P.powerPush B) := by
  constructor
  · intro i
    exact ((hb.powers (P i)).prod univ).symm
  · intro i j
    simp only [powerPush, of_apply, powerMap_apply]
    rw [prod_comm (f := fun u v => B u v ^ (P j u * P i v))]
    have eval (f : ι → G →* H) (g : G) : (∏ i, f i) g = ∏ i, f i g :=
      map_prod (MonoidHom.eval g) f univ
    rw [map_prod (bilinear q), eval]
    simp only [← prod_mul_distrib, map_prod]
    refine prod_congr rfl fun u _ => prod_congr rfl fun v _ => ?_
    rw [mul_comm (P j v), ← mul_zpow, hb.sym, map_zpow, map_zpow, MonoidHom.zpow_apply,
      zpow_mul]

end RepresentsQuadratic
end CatLib.AbelianThreeCocycle
