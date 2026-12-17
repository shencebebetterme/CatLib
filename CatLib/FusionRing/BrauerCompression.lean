/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:30:09 +08:00
-/
module

public import Mathlib.Algebra.BrauerGroup.Defs
public import Mathlib.Algebra.Central.Basic
public import Mathlib.Data.Matrix.Basis
public import Mathlib.RingTheory.SimpleRing.Field
public import Mathlib.RingTheory.SimpleRing.Congr
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Extracting an operator from a trivial Brauer class

In a split matrix algebra a single diagonal matrix unit compresses
every matrix to a scalar multiple of itself. Transfer that unit
through a stable matrix equivalence, then take a nonzero entry.
An elementary matrix in the opposite position shows that this
entry has the same compression property in the original algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.ActionSpan
open Matrix
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u v
variable {K : Type u} [Field K]

theorem compression_of_matrix {S : Type*} [Ring S] [Algebra K S] {n m : ℕ} (hm : m ≠ 0)
    (e : Matrix (Fin n) (Fin n) S ≃ₐ[K] Matrix (Fin m) (Fin m) K) :
    ∃ x : S, x ≠ 0 ∧ ∀ y : S, ∃ c : K, x * y * x = c • x := by
  let j : Fin m := ⟨0,Nat.pos_of_ne_zero hm⟩
  let E : Matrix (Fin m) (Fin m) K := single j j 1
  let P := e.symm E
  have nz : P ≠ 0 := by
    have v : E j j = 1 := by simp [E]
    intro h
    have ez : E = 0 := e.symm.injective (h.trans (map_zero e.symm).symm)
    rw [ez, Matrix.zero_apply] at v
    exact zero_ne_one v
  have reduce (Y : Matrix (Fin n) (Fin n) S) : P * Y * P = e Y j j • P := by
    apply e.injective
    rw [map_mul,map_mul,map_smul,show e P = E from e.apply_symm_apply _]
    simp [E,smul_single]
  obtain ⟨a,b,h⟩ : ∃ a b, P a b ≠ 0 := by
    by_contra! z
    exact nz (Matrix.ext z)
  refine ⟨P a b,h,fun y => ⟨e (single b a y) j j,?_⟩⟩
  have q := congrArg (fun M => M a b) (reduce (single b a y))
  simpa only [Matrix.mul_apply,Matrix.single_apply,ite_and,ite_mul,mul_ite,
    zero_mul,mul_zero,Finset.sum_ite_eq,Finset.sum_ite_eq',Finset.mem_univ,ite_true,Matrix.smul_apply] using q

/-- The scalar algebra in an arbitrary larger universe. -/
def scalarCSA (K : Type u) [Field K] : CSA.{u,max u v} K where
  toAlgCat := AlgCat.of K (ULift.{v} K)
  isCentral := ⟨fun x _ => ⟨x.down,rfl⟩⟩
  isSimple := IsSimpleRing.of_ringEquiv (ULift.ringEquiv : ULift.{v} K ≃+* K).symm
    ((isSimpleRing_iff_isField K).mpr (Field.toIsField K))
  fin_dim := (ULift.algEquiv (R := K) (A := K)).symm.toLinearEquiv.finiteDimensional

theorem compression_of_trivial_brauer (B : CSA.{u,max u v} K)
    (split : Subsingleton (BrauerGroup.{u,max u v} K)) :
    ∃ x : B, x ≠ 0 ∧ ∀ y : B, ∃ c : K, x * y * x = c • x := by
  have eq : IsBrauerEquivalent B (scalarCSA.{u,v} K) :=
    Quotient.exact (split.elim (Quotient.mk (Brauer.CSA_Setoid K) B)
      (Quotient.mk (Brauer.CSA_Setoid K) (scalarCSA.{u,v} K)))
  obtain ⟨n,m,_,hm,⟨e⟩⟩ := eq
  let u : scalarCSA.{u,v} K ≃ₐ[K] K := ULift.algEquiv (R := K) (A := K)
  exact compression_of_matrix hm (e.trans u.mapMatrix)

/-- Raise the carrier universe before comparing the algebra with scalars. -/
def liftCSA (B : CSA.{u,v} K) : CSA.{u,max u v} K where
  toAlgCat := AlgCat.of K (ULift.{u} B)
  isCentral := by
    change Algebra.IsCentral K (ULift.{u} B)
    refine ⟨fun x hx => ?_⟩
    have h : x.down ∈ Subalgebra.center K B :=
      Subalgebra.mem_center_iff.mpr fun y =>
        congrArg ULift.down (Subalgebra.mem_center_iff.mp hx (ULift.up y))
    obtain ⟨c,hc⟩ := Algebra.IsCentral.out h
    exact ⟨c,ULift.down_injective hc⟩
  isSimple := IsSimpleRing.of_ringEquiv (ULift.ringEquiv : ULift.{u} B ≃+* B).symm
    B.isSimple
  fin_dim := (ULift.algEquiv (R := K) : ULift.{u} B ≃ₐ[K] B).symm.toLinearEquiv.finiteDimensional

theorem compression_of_brauer (B : CSA.{u,v} K)
    (split : Subsingleton (BrauerGroup.{u,max u v} K)) :
    ∃ x : B, x ≠ 0 ∧ ∀ y : B, ∃ c : K, x * y * x = c • x := by
  obtain ⟨x,hx,h⟩ := compression_of_trivial_brauer (liftCSA B) split
  let e : liftCSA B ≃ₐ[K] B := ULift.algEquiv (R := K) (A := B)
  refine ⟨e x, fun a => hx (e.injective (a.trans (map_zero e).symm)), ?_⟩
  intro y
  obtain ⟨c,hc⟩ := h (e.symm y)
  have q := congrArg e hc
  rw [map_mul,map_mul,e.apply_symm_apply,map_smul] at q
  exact ⟨c,q⟩

end CatLib.ActionSpan
