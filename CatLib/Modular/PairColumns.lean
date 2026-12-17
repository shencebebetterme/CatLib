/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 22:18:41 +08:00
-/
module

public import CatLib.Modular.CongruenceCoordinates

/-! # Extending an intertwining identity on pairs of basis vectors -/

@[expose] public section
noncomputable section
namespace CatLib
open scoped Classical
open CongruenceProjection
variable {L W : Type*} [Fintype L] [AddCommGroup W] [Module ℂ W]
local notation "V" => EuclideanSpace ℂ L

/-- Checking bilinear intertwining identities on the Euclidean simple basis suffices. -/
theorem equivariant_pair_of_columns (A : L → L → W) (R : W →ₗ[ℂ] W) (f g : V →ₗ[ℂ] V)
    (columns : ∀ i j : L, R (A i j) =
      ∑ k : L, ∑ l : L, ((f (basisVector i)) k * (g (basisVector j)) l) • A k l) (v w : V) :
    R (∑ i : L, ∑ j : L, (v i*w j) • A i j) =
      ∑ i : L, ∑ j : L, (f v i*g w j) • A i j := by
  let q (a b : V) := ∑ i : L, ∑ j : L, (a i*b j) • A i j
  let e := (EuclideanSpace.basisFun L ℂ).toBasis
  let B : V →ₗ[ℂ] V →ₗ[ℂ] W := e.constr ℂ (fun i => e.constr ℂ (A i))
  have expand (a b : V) : B a b = q a b := by
    simp only [B,Module.Basis.constr_apply_fintype,LinearMap.sum_apply,LinearMap.smul_apply,
      Finset.smul_sum,smul_smul]
    change (∑ i, ∑ j, (e.equivFun a i * e.equivFun b j) • A i j) = _
    have coord (x : V) (i : L) : e.equivFun x i = x i := by
      rw [Module.Basis.equivFun_apply,show e = (EuclideanSpace.basisFun L ℂ).toBasis from rfl,
        OrthonormalBasis.coe_toBasis_repr_apply,EuclideanSpace.basisFun_repr]
    simp only [coord,q]
  have row (i : L) : R.comp (B (e i)) = (B (f (e i))).comp g := by
    apply e.ext
    intro j
    change R (B (e i) (e j)) = B (f (e i)) (g (e j))
    rw [show B (e i) (e j) = A i j from by simp only [B,Module.Basis.constr_basis],expand]
    simpa only [e,OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply,basisVector] using columns i j
  have col : R.comp (B.flip w) = (B.flip (g w)).comp f := by
    apply e.ext
    intro i
    change R (B (e i) w) = B (f (e i)) (g w)
    exact DFunLike.congr_fun (row i) w
  calc
    R (q v w) = R (B v w) := congrArg R (expand v w).symm
    _ = B (f v) (g w) := DFunLike.congr_fun col v
    _ = q (f v) (g w) := expand (f v) (g w)

end CatLib