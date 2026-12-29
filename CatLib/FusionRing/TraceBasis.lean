/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:33:08 +08:00
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Analysis.Complex.Basic

/-! # An integral basis with a trace pairing

The unit coefficient is a trace even for signed structure constants.
Cyclicity forces commutators of basis elements to vanish at the unit
and at the duals of both inputs.
-/

@[expose] public section
noncomputable section
namespace CatLib
open Finset
open scoped Classical

/-- A basis whose coefficient at the unit pairs dual elements. The
other multiplication coefficients can have either sign. -/
structure IntegralTraceBasis (I A : Type*) [Ring A] where
  basis : Module.Basis I ℤ A
  unit : I
  dual : I → I
  invol : Function.Involutive dual
  one : basis unit = 1
  pair : ∀ i j, basis.repr (basis i * basis (dual j)) unit = if i = j then 1 else 0

namespace IntegralTraceBasis
variable {I A : Type*} [Ring A] (B : IntegralTraceBasis I A)
local notation "b" => B.basis
local notation "u" => B.unit
local notation "s" => B.dual

theorem coord (x : A) (j : I) : B.basis.repr (x * b (s j)) u = B.basis.repr x j := by
  have h : (B.basis.coord u).comp (LinearMap.mulRight ℤ (b (s j))) = B.basis.coord j := by
    apply B.basis.ext
    intro i
    change B.basis.repr (b i * b (s j)) u = B.basis.repr (b i) j
    rw [B.pair,B.basis.repr_self_apply]
  exact DFunLike.congr_fun h x

theorem dual_unit : s u = u := by
  have m := B.pair u u
  rw [B.one,one_mul,B.basis.repr_self_apply] at m
  split_ifs at m <;> simp_all

theorem tracial (x y : A) : B.basis.repr (x * y) u = B.basis.repr (y * x) u := by
  have h (i : I) : (B.basis.coord u).comp (LinearMap.mulLeft ℤ (b i)) =
      (B.basis.coord u).comp (LinearMap.mulRight ℤ (b i)) := by
    apply B.basis.ext
    intro j
    change B.basis.repr (b i * b j) u = B.basis.repr (b j * b i) u
    have c (a k : I) := B.pair a (s k)
    simp only [B.invol _] at c
    have eq : i = s j ↔ j = s i := by
      constructor <;> rintro rfl <;> exact (B.invol _).symm
    rw [c,c,if_congr eq rfl rfl]
  have g : (B.basis.coord u).comp (LinearMap.mulRight ℤ y) =
      (B.basis.coord u).comp (LinearMap.mulLeft ℤ y) :=
    B.basis.ext fun i => DFunLike.congr_fun (h i) y
  exact DFunLike.congr_fun g x

def bracket (i j : I) := b i * b j - b j * b i

theorem cycle (i j k : I) :
    B.basis.repr (B.bracket i j) (s k) = B.basis.repr (B.bracket k i) (s j) := by
  rw [← B.coord,← B.coord (B.bracket k i),B.invol,B.invol]
  simp only [bracket,sub_mul,map_sub,Finsupp.sub_apply]
  rw [B.tracial (b i * b j),← mul_assoc, mul_assoc (b j) (b i), B.tracial (b j)]

theorem off_unit (i j : I) : B.basis.repr (B.bracket i j) u = 0 := by
  rw [bracket,map_sub,Finsupp.sub_apply,B.tracial,sub_self]

theorem off_left (i j : I) : B.basis.repr (B.bracket i j) (s i) = 0 := by
  rw [B.cycle,bracket,sub_self,map_zero,Finsupp.zero_apply]

theorem off_right (i j : I) : B.basis.repr (B.bracket i j) (s j) = 0 := by
  rw [B.cycle,B.off_left]

variable (χ : A →+* ℂ)

theorem kill (i j : I) : χ (B.bracket i j) = 0 := by
  simp [bracket,mul_comm]

end IntegralTraceBasis
end CatLib
