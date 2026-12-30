/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 01:15:23 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AdjointSpectra
public import CatLib.FusionCategory.Frobenius.AdicIrreducible
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! # Reconstruct a character from restrictions to curves

A function on a group has trace rank at most d² if the matrices of
values at products have rank at most d². It suffices for one restriction
to be an irreducible character of dimension d. The trace pairing there
allows us to realize the function on the same space, without asking for
a surjection from that subgroup.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion
open Module LinearMap Matrix
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {G A V I K : Type} [Group G] [Group A] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] [Fintype I] [NormedField K]
  {κ : ℂ →+* K} {σ : Representation ℂ G V}

variable (V) in
def TraceRankBound (f : A → ℂ) : Prop :=
  ∀ (J : Type) [Fintype J] [DecidableEq J], finrank ℂ (End ℂ V) < Fintype.card J →
    ∀ x y : J → A, (Matrix.of fun i j => f (x i * y j)).det = 0

omit [FiniteDimensional ℂ V] in
theorem independent_of_trace_det {J : Type} [Fintype J] [DecidableEq J]
    {x y : J → G} (h : (Matrix.of fun i j => character σ (x i * y j)).det ≠ 0) :
    LinearIndependent ℂ (σ ∘ y) := by
  let L : End ℂ V →ₗ[ℂ] (J → ℂ) := LinearMap.pi fun i => traceFunctional (σ (x i))
  apply LinearIndependent.of_comp L
  have eq : (L ∘ σ ∘ y) = (Matrix.of fun i j => character σ (x i * y j)).col := by
    funext j i
    change trace ℂ V (σ (x i) * σ (y j)) = trace ℂ V (σ (x i * y j))
    rw [map_mul σ]
  rw [eq]
  exact Matrix.linearIndependent_cols_of_det_ne_zero h

theorem traceRankBound_character (σ : Representation ℂ G V) :
    TraceRankBound V (character σ) := by
  intro J _ _ size x y
  by_contra h
  exact size.not_ge (independent_of_trace_det h).fintype_card_le_finrank

theorem operator_basis (ir : σ.IsIrreducible) :
    ∃ (J : Type) (_ : Fintype J) (u : J → G) (b : Basis J ℂ (End ℂ V)),
      ∀ j, b j = σ (u j) := by
  obtain ⟨J,u,_,span,ind⟩ := exists_linearIndependent' ℂ σ
  rw [span_operators σ ir] at span
  let b := Basis.mk ind span.ge
  let := Fintype.ofEquiv (Fin (finrank ℂ (End ℂ V))) ((Module.finBasis ℂ _).indexEquiv b)
  exact ⟨J,inferInstance,u,b,fun j => Basis.mk_apply _ _ j⟩

namespace TraceRankBound

variable (b : Basis I ℂ (End ℂ V))

omit [Fintype I] in
theorem separates {T U : End ℂ V}
    (e : ∀ i, trace ℂ V (T * b i) = trace ℂ V (U * b i)) : T = U :=
  traceFunction_injective (b.ext e)

def coordinates : End ℂ V ≃ₗ[ℂ] (I → ℂ) :=
  LinearEquiv.ofInjectiveOfFinrankEq
    (LinearMap.pi fun i => (trace ℂ V).comp (LinearMap.mulRight ℂ (b i)))
    (fun _ _ e => separates b (congrFun e))
    (by rw [finrank_pi,Module.finrank_eq_card_basis b])

variable {f : A → ℂ} {T : A → End ℂ V} {u : I → A}

/-- Only one additional row and column are needed. The top square
is the matrix of the perfect trace pairing in an operator basis. -/
theorem product (h : TraceRankBound V f) (cyc : ∀ x y, f (x*y) = f (y*x))
    (tests : ∀ x i, trace ℂ V (T x * b i) = f (x * u i))
    (values : ∀ i, T (u i) = b i) (x y : A) : f (x*y) = trace ℂ V (T x * T y) := by
  classical
  let X : Option I → A := fun i => i.elim x u
  let Y : Option I → A := fun i => i.elim y u
  have size : finrank ℂ (End ℂ V) < Fintype.card (Option I) := by
    rw [Fintype.card_option,Module.finrank_eq_card_basis b]
    exact Nat.lt_succ_self _
  obtain ⟨a,ne,zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr (h _ size X Y)
  have e (i : Option I) : ∑ j, a j * f (X i * Y j) = 0 := by
    simpa only [mulVec,dotProduct,of_apply,Pi.zero_apply,mul_comm] using congrFun zero i
  let S := ∑ j, a j • T (Y j)
  have z : S = 0 := by
    apply separates b
    intro i
    rw [zero_mul,map_zero]
    simp only [S,Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,smul_eq_mul,tests]
    exact (Finset.sum_congr rfl (fun j _ => congrArg (a j * ·) (cyc _ _))).trans (e (some i))
  have an : a none ≠ 0 := by
    intro hn
    apply ne
    have l : ∑ j, a (some j) • b j = 0 := by
      simpa only [S,Fintype.sum_option,hn,zero_smul,zero_add,Y,Option.elim_some,values] using z
    funext j
    cases j with
    | none => exact hn
    | some i => exact Fintype.linearIndependent_iff.mp b.linearIndependent (a ∘ some) l i
  have z' : trace ℂ V (T x * S) = 0 := by rw [z,mul_zero,map_zero]
  simp only [S,Fintype.sum_option,mul_add,Finset.mul_sum,mul_smul_comm,map_add,map_sum,
    map_smul,smul_eq_mul,Y,Option.elim_some,Option.elim_none,values,tests] at z'
  have p := e none
  rw [Fintype.sum_option] at p
  apply mul_left_cancel₀ an
  exact add_right_cancel (p.trans z'.symm)

/-- Recover a continuous representation from a function whose
restriction to the given group is an irreducible character. -/
theorem reconstruct [TopologicalSpace A] [IsTopologicalGroup A]
    (h : TraceRankBound V f) (cyc : ∀ x y, f (x*y) = f (y*x))
    (cont : Continuous (fun x => κ (f x))) (i : G →* A)
    (ir : σ.IsIrreducible) (eq : ∀ g, f (i g) = character σ g) :
    ∃ τ : Representation ℂ A V, PlaceContinuous κ τ ∧ character τ = f ∧ pull τ i = σ := by
  obtain ⟨J,fin,g,B,op⟩ := operator_basis ir
  let u := i ∘ g
  let R := coordinates B
  let T (a : A) := R.symm fun j => f (a * u j)
  have tests (a j) : trace ℂ V (T a * B j) = f (a * u j) :=
    congrFun (R.apply_symm_apply (fun j => f (a * u j))) j
  have onG (a : G) : T (i a) = σ a := by
    apply separates B
    intro j
    rw [tests,op,← map_mul σ]
    exact (congrArg f (map_mul i a (g j)).symm).trans (eq _)
  have values (j) : T (u j) = B j := (onG _).trans (op _).symm
  have rep := product B h cyc tests values
  have right (a : A) (s : G) : T (a * i s) = T a * σ s := by
    apply separates B
    intro j
    rw [tests,mul_assoc,op,mul_assoc,← map_mul σ,← onG (s*g j),map_mul i,← rep]
    rfl
  let τ : Representation ℂ A V := {
    toFun := T
    map_one' := by rw [← map_one i,onG,map_one]
    map_mul' := by
      intro x y
      apply separates B
      intro j
      rw [tests,mul_assoc,rep]
      change trace ℂ V (T x * T (y * i (g j))) = _
      rw [right,op,mul_assoc] }
  refine ⟨τ,?_,?_,MonoidHom.ext onG⟩
  · apply PlaceContinuous.of_tests (fun j => (trace ℂ V).comp (LinearMap.mulRight ℂ (B j)))
    · intro z hz
      apply separates B
      intro j
      rw [zero_mul,map_zero]
      exact hz j
    intro j
    change Continuous (fun x => κ (trace ℂ V (T x * B j)))
    simp_rw [tests]
    exact cont.comp (continuous_id.mul continuous_const)
  funext a
  change trace ℂ V (T a) = f a
  have e := rep a (i 1)
  rwa [onG,map_one σ,map_one i,mul_one,mul_one,eq_comm] at e

end TraceRankBound

end CatLib.Frobenius.External.Companion
