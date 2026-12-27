/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:52:15 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.Cartan.Datum
public import CatLib.HopfAlgebra.Quantum.SerreExpansion
public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.RingQuot
public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic

/-! # The Drinfeld–Jimbo presentation (EGNO Definition 5.7.1)

A positive symmetrizer is part of the input. This allows arbitrary
symmetrizable generalized Cartan matrices and includes finite Cartan
matrices with a chosen symmetrizer. The q-Serre relations are written
integrally. The theorem `serre_eq_zero_iff_divided` recovers EGNO's
displayed relations whenever the divisions make sense.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup
set_option backward.isDefEq.respectTransparency false

/-- A symmetrized generalized Cartan matrix and an admissible parameter.
The equality of the two weighted off-diagonal entries forces the zero
pattern to be symmetric. There is no finite-type restriction. -/
structure Datum (k ι : Type*) [Field k] extends CartanDatum ι where
  q : kˣ
  admissible : ∀ i, ((q ^ d i : kˣ) : k) ≠ ((q ^ d i : kˣ) : k)⁻¹

variable {k ι : Type*} [Field k] (D : Datum k ι)

namespace Datum

/-- A finite-type input using Mathlib's Cartan matrices. -/
def ofFinite [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℤ} (h : A.IsFiniteCartan)
    (d : ι → ℕ) (pos : ∀ i, 0 < d i)
    (symm : ∀ i j, (d i : ℤ) * A i j = (d j : ℤ) * A j i) (q : kˣ)
    (ok : ∀ i, ((q ^ d i : kˣ) : k) ≠ ((q ^ d i : kˣ) : k)⁻¹) : Datum k ι :=
  ⟨⟨A, h.diag, h.offDiag_nonpos, d, pos, symm⟩, q, ok⟩

/-- The local parameter qᵢ. -/
def param (i : ι) : kˣ := D.q ^ D.d i

/-- The nonnegative off-diagonal multiplicity −aᵢⱼ. -/
def mult (i j : ι) : ℕ := (-D.A i j).toNat

theorem neg_mult {i j : ι} (h : i ≠ j) : -(D.mult i j : ℤ) = D.A i j := by
  have := D.offDiag_nonpos i j h
  unfold mult
  omega

/-- On different nodes the integral Serre exponent is one more than the edge multiplicity. -/
theorem serreExp_eq {i j : ι} (h : i ≠ j) : D.serreExp i j = D.mult i j + 1 := by
  unfold CartanDatum.serreExp
  rw [← D.neg_mult h]
  omega

/-- The scalar qᵢᵃⁱʲ in (5.12). -/
def w (i j : ι) := weight (D.param i) (D.A i j)

theorem w_symm (i j : ι) : D.w i j = D.w j i := by
  unfold w param weight
  rw [← zpow_natCast, ← zpow_natCast D.q (D.d j), ← zpow_mul, ← zpow_mul, D.symm]

theorem w_inv (i j : ι) : (D.w i j)⁻¹ = weight (D.param i)⁻¹ (D.A i j) := by
  rw [w, weight_inv, weight_eq, weight_eq, zpow_neg]

theorem w_ne_zero (i j : ι) : D.w i j ≠ 0 := Units.ne_zero _

/-- The inverse scalar denominator in (5.13). -/
def coeff (i : ι) : k := ((D.param i : k) - (D.param i : k)⁻¹)⁻¹

theorem coeff_ne_zero (i : ι) : D.coeff i ≠ 0 := inv_ne_zero (sub_ne_zero.mpr (D.admissible i))

end Datum

/-- The Chevalley generators and the two toral generators for each node. -/
inductive Generator (ι : Type*)
  | E (i : ι)
  | F (i : ι)
  | K (i : ι)
  | Kinv (i : ι)

open Generator

local notation "g" => FreeAlgebra.ι k (X := Generator ι)

/-- The relations of EGNO (5.12)–(5.15). The conjugation laws are
written after multiplying on the right by Kᵢ. -/
inductive Relation (D : Datum k ι) :
    FreeAlgebra k (Generator ι) → FreeAlgebra k (Generator ι) → Prop
  | inv_right (i) : Relation D (g (K i) * g (Kinv i)) 1
  | inv_left (i) : Relation D (g (Kinv i) * g (K i)) 1
  | torus (i j) : Relation D (g (K i) * g (K j)) (g (K j) * g (K i))
  | pos (i j) : Relation D (g (K i) * g (E j)) (D.w i j • (g (E j) * g (K i)))
  | neg (i j) : Relation D (g (K i) * g (F j)) ((D.w i j)⁻¹ • (g (F j) * g (K i)))
  | comm (i) : Relation D (g (E i) * g (F i) - g (F i) * g (E i))
      (D.coeff i • (g (K i) - g (Kinv i)))
  | cross (i j) (h : i ≠ j) : Relation D (g (E i) * g (F j)) (g (F j) * g (E i))
  | serreE (i j) (h : i ≠ j) :
      Relation D (serre (D.param i) (D.mult i j) (g (E i)) (g (E j))) 0
  | serreF (i j) (h : i ≠ j) :
      Relation D (serre (D.param i) (D.mult i j) (g (F i)) (g (F j))) 0

/-- The quantized enveloping algebra of the given Cartan datum. -/
abbrev U := RingQuot (Relation D)

/-- The canonical generators of the quotient. -/
def gen (a : Generator ι) : U D := RingQuot.mkAlgHom k (Relation D) (g a)

abbrev E (i : ι) := gen D (.E i)
abbrev F (i : ι) := gen D (.F i)
abbrev K (i : ι) := gen D (.K i)
abbrev Kinv (i : ι) := gen D (.Kinv i)

/-- Conditions on the images of the generators under an algebra map. -/
structure Relations {B : Type*} [Ring B] [Algebra k B] (v : Generator ι → B) : Prop where
  inv_right (i) : v (.K i) * v (.Kinv i) = 1
  inv_left (i) : v (.Kinv i) * v (.K i) = 1
  torus (i j) : v (.K i) * v (.K j) = v (.K j) * v (.K i)
  pos (i j) : v (.K i) * v (.E j) = D.w i j • (v (.E j) * v (.K i))
  neg (i j) : v (.K i) * v (.F j) = (D.w i j)⁻¹ • (v (.F j) * v (.K i))
  comm (i) : v (.E i) * v (.F i) - v (.F i) * v (.E i) =
    D.coeff i • (v (.K i) - v (.Kinv i))
  cross (i j) (h : i ≠ j) : v (.E i) * v (.F j) = v (.F j) * v (.E i)
  serreE (i j) (h : i ≠ j) : serre (D.param i) (D.mult i j) (v (.E i)) (v (.E j)) = 0
  serreF (i j) (h : i ≠ j) : serre (D.param i) (D.mult i j) (v (.F i)) (v (.F j)) = 0

theorem relations : Relations D (gen D) := by
  constructor
  · intro i; simpa [gen] using RingQuot.mkAlgHom_rel k (Relation.inv_right (D := D) i)
  · intro i; simpa [gen] using RingQuot.mkAlgHom_rel k (Relation.inv_left (D := D) i)
  · intro i j; simpa [gen] using RingQuot.mkAlgHom_rel k (Relation.torus (D := D) i j)
  · intro i j; simpa [gen] using RingQuot.mkAlgHom_rel k (Relation.pos (D := D) i j)
  · intro i j; simpa [gen] using RingQuot.mkAlgHom_rel k (Relation.neg (D := D) i j)
  · intro i; simpa [gen] using RingQuot.mkAlgHom_rel k (Relation.comm (D := D) i)
  · intro i j h; simpa [gen] using RingQuot.mkAlgHom_rel k (Relation.cross (D := D) i j h)
  · intro i j h
    simpa [gen, map_serre] using RingQuot.mkAlgHom_rel k (Relation.serreE (D := D) i j h)
  · intro i j h
    simpa [gen, map_serre] using RingQuot.mkAlgHom_rel k (Relation.serreF (D := D) i j h)

variable {B : Type*} [Ring B] [Algebra k B]

/-- The algebra map induced by any family satisfying the defining relations. -/
def lift (v : Generator ι → B) (h : Relations D v) : U D →ₐ[k] B :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k v, by
    intro x y hxy
    cases hxy <;> simp only [map_mul, map_sub, map_smul, map_one, map_zero, map_serre,
      FreeAlgebra.lift_ι_apply]
    · exact h.inv_right _
    · exact h.inv_left _
    · exact h.torus _ _
    · exact h.pos _ _
    · exact h.neg _ _
    · exact h.comm _
    · exact h.cross _ _ (by assumption)
    · exact h.serreE _ _ (by assumption)
    · exact h.serreF _ _ (by assumption)⟩

@[simp] theorem lift_gen (v : Generator ι → B) (h : Relations D v) (a : Generator ι) :
    lift D v h (gen D a) = v a := by
  rw [gen, lift, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

theorem hom_ext {S : Type*} [Semiring S] [Algebra k S] {a b : U D →ₐ[k] S} (h : ∀ i, a (gen D i) = b (gen D i)) : a = b :=
  RingQuot.ringQuot_ext' k a b (FreeAlgebra.hom_ext (funext h))

theorem adjoin_range_gen : Algebra.adjoin k (Set.range (gen D)) = ⊤ := by
  let S := Algebra.adjoin k (Set.range (gen D))
  apply top_unique
  intro x hx
  clear hx
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective k (Relation D) x
  change RingQuot.mkAlgHom k (Relation D) a ∈ S
  induction a using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact S.algebraMap_mem r
  | grade1 i => exact Algebra.subset_adjoin (Set.mem_range_self i)
  | mul _ _ ha hb => rw [map_mul]; exact S.mul_mem ha hb
  | add _ _ ha hb => rw [map_add]; exact S.add_mem ha hb

end CatLib.QuantumGroup
