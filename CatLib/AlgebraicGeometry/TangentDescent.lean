/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:58:10 +08:00
-/
module

public import CatLib.AlgebraicGeometry.MixedSmallExtension
public import CatLib.AlgebraicGeometry.DualPoints
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Descent of tangent surjectivity along a field extension

An extension of fields has a linear retraction fixing the unit. The
constant terms of a lifted dual point are prescribed over the ground
field, so applying this retraction to its tangent part preserves the
product rule.
-/

@[expose] public section
noncomputable section
namespace CatLib.Affine
open TrivSqZeroExt
set_option maxHeartbeats 600000

variable {k K A B : Type} [Field k] [Field K] [Algebra k K]
    [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

theorem retract_scalar {φ : K →ₗ[k] k} (h : φ 1 = 1) (a : k) :
    φ (algebraMap k K a) = a := by
  rw [← mul_one (algebraMap k K a),← Algebra.smul_def,map_smul,h,smul_eq_mul,mul_one]

theorem retract_mul (φ : K →ₗ[k] k) (a : k) (b : K) :
    φ (algebraMap k K a * b) = a * φ b := by
  rw [← Algebra.smul_def,map_smul,smul_eq_mul]

theorem LiftsResidueTangents.descend {f : A →ₐ[k] B} {e : B →ₐ[k] k}
    (ht : LiftsResidueTangents f ((Algebra.ofId k K).comp e)) : TangentSurjective f e := by
  apply LiftsDualPoints.tangentSurjective
  intro p hp
  let i := algebraMap k K
  let := ((algebraMap K (DualNumber K)).comp i).toAlgebra
  let q : A →ₐ[k] DualNumber K := {
    toFun a := (i (p a).fst, i (p a).snd)
    map_one' := by simp; rfl
    map_zero' := by simp; rfl
    map_add' := by intros; simp; rfl
    map_mul' := by
      intro a b
      apply TrivSqZeroExt.ext
      · simp; rfl
      · change i (p (a * b)).snd =
          i (p a).fst * i (p b).snd + i (p a).snd * i (p b).fst
        simp [snd_mul,mul_comm]
    commutes' := by
      intro x
      rw [p.commutes]
      change (i x,i 0) = (i x,0)
      rw [map_zero] }
  have hq (a : A) : (residueDual K) (q a) = ((Algebra.ofId k K).comp e) (f a) :=
    congrArg i (DFunLike.congr_fun hp a)
  obtain ⟨u,hu,huf⟩ := ht _ (residueDual K) small_dual q hq
  obtain ⟨φ,hφ⟩ := Module.Projective.exists_dual_eq_one k (one_ne_zero : (1 : K) ≠ 0)
  have fst (b : B) : (u b).fst = algebraMap k K (e b) := hu b
  let v : B →ₐ[k] DualNumber k := {
    toFun b := (e b, φ (u b).snd)
    map_one' := by simp; rfl
    map_zero' := by simp; rfl
    map_add' := by intros; simp; rfl
    map_mul' := by
      intro a b
      apply TrivSqZeroExt.ext
      · simp; rfl
      · change φ (u (a*b)).snd = e a * φ (u b).snd + φ (u a).snd * e b
        simp only [map_mul,snd_mul,fst,map_add,smul_eq_mul,op_smul_eq_mul,retract_mul]
        rw [mul_comm _ (algebraMap k K _),retract_mul,mul_comm (e b)]
    commutes' := by
      intro x
      rw [e.commutes,u.commutes]
      change (x,φ 0) = (x,0)
      rw [map_zero] }
  refine ⟨v,rfl,AlgHom.ext (fun a => ?_)⟩
  apply TrivSqZeroExt.ext
  · exact (DFunLike.congr_fun hp a).symm
  · change φ (u (f a)).snd = (p a).snd
    rw [show u (f a) = q a from DFunLike.congr_fun huf a]
    exact retract_scalar hφ (p a).snd

end CatLib.Affine
