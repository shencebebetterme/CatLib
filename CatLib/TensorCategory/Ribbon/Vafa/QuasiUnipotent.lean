/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 12:35:59 +08:00
-/
module

public import CatLib.TensorCategory.Ribbon.Vafa.Doubling
public import CatLib.CategoryTheory.Abelian.CentralNilpotence

/-! # Etingof's quasi-unipotence theorem for braided finite tensor categories

The product of the orders of the simple Casimir scalars works on
every object. Twice that exponent works for all double braidings.
-/

@[expose] public section
noncomputable section
namespace CatLib.Vafa
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C]
  [MonoidalPreadditive C] [BraidedCategory C] [RigidCategory C]

/-- Casimir viewed in the endomorphism ring. -/
def casimirEnd (X : C) : End X := .of ((casimir C).hom.app X)

/-- Monodromy in the endomorphism ring. -/
def monodromyEnd (X Y : C) : End (X ⊗ Y) := .of (doubleBraiding X Y).hom

def leftFactor (X Y : C) : End (X ⊗ Y) := (tensorLeft X).mapEnd Y (casimirEnd Y)
def rightFactor (X Y : C) : End (X ⊗ Y) := (tensorRight Y).mapEnd X (casimirEnd X)

omit [Abelian C] [MonoidalPreadditive C] in
theorem z_natural {X Y : C} (f : X ⟶ Y) :
    f ≫ (casimirEnd Y).asHom = (casimirEnd X).asHom ≫ f := (casimir C).hom.naturality f

omit [Abelian C] [MonoidalPreadditive C] in
theorem z_comm {X : C} (a : End X) : Commute a (casimirEnd X) :=
  End.ext (z_natural a.asHom).symm

omit [Abelian C] [MonoidalPreadditive C] in
theorem mz_eq (X Y : C) :
    monodromyEnd X Y ^ 2 * casimirEnd (X ⊗ Y) =
      leftFactor X Y * rightFactor X Y := by
  rw [pow_two,mul_assoc,(z_comm _).eq]
  apply End.ext
  rw [End.mul_asHom,End.mul_asHom,End.mul_asHom,Category.assoc]
  exact (casimir_tensor X Y).trans (tensorHom_def _ _)

omit [Abelian C] [MonoidalPreadditive C] in
theorem factors_comm (X Y : C) :
    Commute (leftFactor X Y) (rightFactor X Y) :=
  End.ext (whisker_exchange (casimirEnd X).asHom (casimirEnd Y).asHom).symm

theorem monodromy_unipotent {n : ℕ} (h : ∀ X : C, IsNilpotent (casimirEnd X ^ n - 1)) (X Y : C) :
    IsNilpotent (monodromyEnd X Y ^ (2*n) - 1) := by
  rw [pow_mul]
  have c := z_comm (monodromyEnd X Y ^ 2)
  apply unipotent_cancel ((c.pow_left n).pow_right n) _ (h _)
  rw [← c.mul_pow,mz_eq,(factors_comm X Y).mul_pow]
  exact unipotent_mul (((factors_comm X Y).pow_left n).pow_right n)
    (map_unipotent (tensorLeft X) (h Y)) (map_unipotent (tensorRight Y) (h X))

variable (k : Type*) [Field k] [IsAlgClosed k] [Linear k C] [MonoidalLinear k C]
    [LocallyFinite k C] [Finite (SimpleClass C)]

include k in
theorem casimir_unipotent :
    ∃ n : ℕ, 0 < n ∧ ∀ X : C, IsNilpotent (casimirEnd X ^ n - 1) := by
  classical
  let := Fintype.ofFinite (SimpleClass C)
  let d (i : SimpleClass C) := orderOf (scalar k i)
  let n := ∏ i : SimpleClass C, d i
  refine ⟨n,Finset.prod_pos fun i _ => (scalar_torsion k i).orderOf_pos,fun X =>
    (LocallyFinite.finite_length (k := k) X).central_unipotent casimirEnd z_natural n ?_⟩
  intro S s
  let i := SimpleClass.of S
  have a : scalar k i ^ n = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (Finset.dvd_prod_of_mem d (Finset.mem_univ i))
  have e : casimirEnd S = (scalar k i : k) • (1 : End S) := End.ext (scalar_eq k S)
  rw [e,smul_pow,← Units.val_pow_eq_pow_val,a,Units.val_one,one_smul,one_pow]

include k in
/-- Etingof, Theorem 4.1. Both exponents are uniform in all objects.
Only local finiteness and finitely many simple classes are needed. -/
theorem quasi_unipotent :
    ∃ n : ℕ, 0 < n ∧ (∀ X : C, IsNilpotent (casimirEnd X ^ n - 1)) ∧
      ∀ X Y : C, IsNilpotent (monodromyEnd X Y ^ (2*n) - 1) := by
  obtain ⟨n,p,h⟩ := casimir_unipotent (C := C) k
  exact ⟨n,p,h,monodromy_unipotent h⟩

end CatLib.Vafa
