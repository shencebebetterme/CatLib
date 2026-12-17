/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 23:52:47 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AlgebraicDerivations
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.Abel

/-! # Connections commuting with nilpotent operators

Pass to the image, extend the connection obtained there, then correct
the defect by a linear section. No choice of Jordan form is required.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open Module

namespace Connection
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {D : Derivation ℤ ℂ ℂ}

def Along (D : Derivation ℤ ℂ ℂ) (f : V →+ V) : Prop :=
  ∀ (z : ℂ) (v : V), f (z • v) = z • f v + D z • v

variable {f g : V →+ V}

def defect {w : W →+ W} (h : Along D f) (k : Along D w) (T : V →ₗ[ℂ] W) : V →ₗ[ℂ] W where
  toFun v := w (T v) - T (f v)
  map_add' x y := by simp only [map_add,add_sub_add_comm]
  map_smul' z v := by
    rw [RingHom.id_apply,map_smul,k,h,map_add,map_smul,map_smul,add_sub_add_right_eq_sub,smul_sub]

def correct (f : V →+ V) (T : End ℂ V) := f + T.toAddMonoidHom

theorem Along.corrected (h : Along D f) (T : End ℂ V) : Along D (correct f T) := by
  intro z v
  change f (z • v) + T (z • v) = z • (f v + T v) + D z • v
  rw [h,map_smul,smul_add]
  abel

variable [FiniteDimensional ℂ V]

def coord (D : Derivation ℤ ℂ ℂ) (V : Type) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] : V →+ V where
  toFun v := (finBasis ℂ V).equivFun.symm fun i => D ((finBasis ℂ V).equivFun v i)
  map_zero' := by simp
  map_add' v w := by
    simp only [map_add,Pi.add_apply]
    rw [← map_add]
    rfl

theorem coord_along (D : Derivation ℤ ℂ ℂ) (V : Type) [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] : Along D (coord D V) := by
  intro z v
  apply (finBasis ℂ V).equivFun.injective
  ext i
  simp only [coord,AddMonoidHom.coe_mk,ZeroHom.coe_mk,LinearEquiv.apply_symm_apply,
    map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Derivation.leibniz]
  ring

theorem extend (D : Derivation ℤ ℂ ℂ) (U : Submodule ℂ V)
    {w : U →+ U} (hw : Along D w) :
    ∃ f : V →+ V, Along D f ∧ ∀ u : U, f u = (w u : V) := by
  obtain ⟨p,hp⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  let h := coord_along D V
  let T := (defect hw h U.subtype).comp p
  refine ⟨_,h.corrected (-T),fun u => ?_⟩
  have e : p u = u := DFunLike.congr_fun hp u
  change coord D V u + -(coord D V (p u) - (w (p u) : V)) = _
  rw [e]
  abel

theorem commute_pow (D : Derivation ℤ ℂ ℂ) (T : End ℂ V) (n : ℕ) (hn : T^n = 0) :
    ∃ f : V →+ V, Along D f ∧ ∀ v, f (T v) = T (f v) := by
  induction n generalizing V with
  | zero =>
    have e : T = 0 := by rw [← mul_one T,← pow_zero T,hn,mul_zero]
    exact ⟨_,coord_along D V,fun v => by simp [e]⟩
  | succ n ih =>
    let U := LinearMap.range T
    let q : V →ₗ[ℂ] U := T.rangeRestrict
    let A : End ℂ U := q.comp U.subtype
    have pow (k : ℕ) (v : V) : ((A^k) (q v) : V) = (T^(k+1)) v := by
      induction k with
      | zero => rw [pow_zero,pow_one]; rfl
      | succ k ih =>
        rw [pow_succ' A,End.mul_apply,pow_succ' T (k+1),End.mul_apply,← ih]
        rfl
    have onto : Function.Surjective q := by
      rintro ⟨w,u,hu⟩
      exact ⟨u,Subtype.ext hu⟩
    have zero : A^n = 0 := by
      apply LinearMap.ext
      intro u
      obtain ⟨v,rfl⟩ := onto u
      exact Subtype.ext ((pow n v).trans (by rw [hn]; rfl))
    obtain ⟨w,hw,c⟩ := ih A zero
    obtain ⟨f,hf,r⟩ := extend D U hw
    obtain ⟨s,hs⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr onto)
    let L := defect hf hw q
    have localZero (u : U) : L u = 0 := by
      change w (A u) - q (f u) = 0
      rw [r,c]; exact sub_self _
    refine ⟨_,hf.corrected (s.comp L),fun v => ?_⟩
    have left : f (q v) + s (L (q v)) = (w (q v) : V) := by
      rw [localZero,map_zero,add_zero,r]
    have right : q (s (L v)) = L v := DFunLike.congr_fun hs _
    refine left.trans ?_
    refine congrArg U.subtype (show w (q v) = q (f v + s (L v)) from ?_)
    rw [map_add,right]
    change w (q v) = q (f v) + (w (q v) - q (f v))
    abel

theorem trace_coord (D : Derivation ℤ ℂ ℂ) (T : End ℂ V) :
    D (LinearMap.trace ℂ V T) =
      LinearMap.trace ℂ V (defect (coord_along D V) (coord_along D V) T) := by
  let b := finBasis ℂ V
  have value (i) : coord D V (b i) = 0 := by
    apply b.equivFun.injective
    ext j
    change b.equivFun (b.equivFun.symm (fun k => D (b.equivFun (b i) k))) j = _
    rw [LinearEquiv.apply_symm_apply,map_zero,Pi.zero_apply,Basis.equivFun_apply,
      Basis.repr_self,Finsupp.single_apply]
    split <;> simp
  rw [LinearMap.trace_eq_matrix_trace ℂ b,LinearMap.trace_eq_matrix_trace ℂ b,
    Matrix.trace,Matrix.trace,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.diag_apply,Matrix.diag_apply,LinearMap.toMatrix_apply,LinearMap.toMatrix_apply]
  change D (b.repr (T (b i)) i) = b.repr (coord D V (T (b i)) - T (coord D V (b i))) i
  rw [value,map_zero,sub_zero,← Basis.equivFun_apply,← Basis.equivFun_apply]
  exact (congrFun (b.equivFun.apply_symm_apply (fun k => D (b.equivFun (T (b i)) k))) i).symm

theorem trace_zero (hf : Along D f) (T : End ℂ V) (e : ∀ v, f (T v) = T (f v)) :
    D (LinearMap.trace ℂ V T) = 0 := by
  let h := coord_along D V
  let L := defect hf h (1 : End ℂ V)
  have eq : defect h h T = L * T - T * L := by
    apply LinearMap.ext
    intro v
    change coord D V (T v) - T (coord D V v) =
      coord D V (T v) - f (T v) - T (coord D V v - f v)
    rw [e,map_sub]; abel
  rw [trace_coord,eq,map_sub,LinearMap.trace_mul_comm,sub_self]

end Connection
end CatLib.Frobenius.External
