/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:57:13 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.LatticeBialgebra
public import CatLib.HopfAlgebra.Quantum.TypeA
public import CatLib.HopfAlgebra.Quantum.VectorOrbit

/-! # The vector module of the general linear quantum group

For dimension `m+1`, extend the root torus of the type A datum to the
coordinate lattice. The Chevalley action is the minuscule orbit of the
first fundamental weight. In dimension one this is the trivial orbit. -/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.GL
open MinusculeOrbit
set_option backward.isDefEq.respectTransparency false
variable {k : Type*} [Field k] (q : kˣ) (m : ℕ) (ok : (q:k) ≠ (q:k)⁻¹)
local notation "D" => Datum.typeA q m ok

/-- The ambient torus has one independent generator per coordinate.
The simple root `i` is the difference of adjacent coordinates. -/
def lattice : LatticeDatum D (Fin (m+1) → ℤ) where
  root i := Pi.single i.castSucc 1 - Pi.single i.succ 1
  pairing i := Pi.evalAddMonoidHom (fun _ => ℤ) i.castSucc -
    Pi.evalAddMonoidHom (fun _ => ℤ) i.succ
  compatible i j := by
    simp only [Datum.typeA, CartanDatum.typeA, CartanMatrix.A, Matrix.of_apply, AddMonoidHom.sub_apply,
      Pi.evalAddMonoidHom_apply, Pi.sub_apply, Pi.single_apply, Fin.ext_iff, Fin.val_castSucc,
      Fin.val_succ, Nat.cast_one, one_mul]
    split_ifs <;> omega

local notation "L" => lattice q m ok
local notation "e" => Pi.basisFun k (Fin (m+1))
local notation "V" => (Fin (m+1) → k)

/-- The general linear quantum group `U_q(gl_{m+1})`. -/
abbrev AlgebraOf := (L).AlgebraOf

/-- The action of a coordinate torus element. -/
def diagonal (μ : Fin (m+1) → ℤ) : Module.End k V :=
  (e).constr k fun a => weight q (μ a) • e a

theorem diagonal_basis (μ : Fin (m+1) → ℤ) (a : Fin (m+1)) :
    diagonal q m μ (e a) = weight q (μ a) • e a :=
  (e).constr_basis k _ _

theorem root_apply (i : Fin m) (a : Fin (m+1)) :
    (L).root i a = (vectorA m).label a i := by
  change (Pi.single i.castSucc 1 - Pi.single i.succ 1 : Fin (m+1) → ℤ) a =
    diff a.val i.val
  simp only [Pi.sub_apply, Pi.single_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, diff]
  split_ifs <;> omega

private theorem action_E (i : Fin m) (a : Fin (m+1)) :
    (vectorA m).action D (E D i) (e a) = if a = i.succ then e i.castSucc else 0 := by
  rw [E, action_gen, generator, step_basis]
  have h : (vectorA m).label a i = -1 ↔ a = i.succ := by
    change diff a.val i.val = -1 ↔ _
    simp only [diff, Fin.ext_iff, Fin.val_succ]
    split_ifs <;> simp_all
  rw [if_congr h rfl rfl]
  split
  · subst a; simp [vectorA]
  · rfl

private theorem action_F (i : Fin m) (a : Fin (m+1)) :
    (vectorA m).action D (F D i) (e a) = if a = i.castSucc then e i.succ else 0 := by
  rw [F, action_gen, generator, step_basis]
  have h : (vectorA m).label a i = 1 ↔ a = i.castSucc := by
    change diff a.val i.val = 1 ↔ _
    simp only [diff, Fin.ext_iff, Fin.val_castSucc]
    split_ifs <;> simp_all
  rw [if_congr h rfl rfl]
  split
  · subst a; simp [vectorA]
  · rfl

/-- Extend the type A minuscule representation by the coordinate torus. -/
def vectorRep : AlgebraOf q m ok →ₐ[k] Module.End k V :=
  (L).lift ((vectorA m).action D) (diagonal q m) {
    zero := by
      apply (e).ext
      intro a
      rw [diagonal_basis]; simp [weight]
    add := fun μ ν => by
      apply (e).ext
      intro a
      simp only [Module.End.mul_apply, diagonal_basis, Pi.add_apply, map_smul,
        smul_smul, weight_add, mul_comm]
    root := fun i => by
      apply (e).ext
      intro a
      rw [diagonal_basis, root_apply, K, action_gen, generator, MinusculeOrbit.diagonal_basis]
      simp [Datum.param, Datum.typeA, CartanDatum.typeA]
    pos := fun μ i => by
      apply (e).ext
      intro a
      simp only [Module.End.mul_apply, diagonal_basis, action_E, LinearMap.smul_apply, map_smul]
      split
      · subst a
        rw [diagonal_basis, smul_smul, show (D).q = q from rfl, ← weight_add]
        simp [lattice]
      · simp
    neg := fun μ i => by
      apply (e).ext
      intro a
      simp only [Module.End.mul_apply, diagonal_basis, action_F, LinearMap.smul_apply, map_smul]
      split
      · subst a
        rw [diagonal_basis, smul_smul]
        have h : (weight q ((L).pairing i μ))⁻¹ = weight q (-(L).pairing i μ) := by
          simp [weight_eq]
        change _ = ((weight q _)⁻¹ * _) • _
        rw [h, ← weight_add]
        simp [lattice]
      · simp }

@[simp] theorem vectorRep_toral (μ : Fin (m+1) → ℤ) (a : Fin (m+1)) :
    vectorRep q m ok ((L).toral μ) (e a) = weight q (μ a) • e a := by
  rw [vectorRep, LatticeDatum.lift_toral, diagonal_basis]

@[simp] theorem vectorRep_E (i : Fin m) (a : Fin (m+1)) :
    vectorRep q m ok ((L).ofRoot (E D i)) (e a) = if a = i.succ then e i.castSucc else 0 := by
  rw [vectorRep, LatticeDatum.lift_ofRoot, action_E]

@[simp] theorem vectorRep_F (i : Fin m) (a : Fin (m+1)) :
    vectorRep q m ok ((L).ofRoot (F D i)) (e a) = if a = i.castSucc then e i.succ else 0 := by
  rw [vectorRep, LatticeDatum.lift_ofRoot, action_F]

end CatLib.QuantumGroup.GL
