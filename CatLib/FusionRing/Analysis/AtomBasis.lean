/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 18:42:59 +08:00
-/
module

public import CatLib.FusionRing.Analysis.Atoms
public import CatLib.FusionRing.Analysis.RealBasis
public import Mathlib.LinearAlgebra.Basis.SMul

/-! # The fusion basis of a canonical fusion bialgebra

Theorem 2.17 of Liu, Palcoux and Wu. Normalize the transformed atoms
by their trace norms. Schur positivity and Plancherel supply all the
fusion basis axioms, including the coefficient of the unit.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionBialgebra
open scoped ComplexOrder Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {I A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
  (P : FusionBialgebra I A)

def atomBasis : Module.Basis I ℂ A :=
  ((Pi.basisFun ℂ I).map P.fourier).unitsSMul
    (fun i => Units.mk0 (P.weight i : ℂ)⁻¹ (inv_ne_zero (P.weight_ne_zero i)))

theorem atomBasis_apply (i : I) : P.atomBasis i = P.atom i := by
  rw [atomBasis,Module.Basis.unitsSMul_apply,Module.Basis.map_apply,Pi.basisFun_apply]
  rfl

theorem atomBasis_repr (x : A) (i : I) :
    P.atomBasis.repr x i = P.trace (star (P.atom i) * x) := by
  have e : P.atomBasis.coord i = P.trace.comp (LinearMap.mulLeft ℂ (star (P.atom i))) := by
    apply P.atomBasis.ext
    intro j
    change P.atomBasis.repr (P.atomBasis j) i = P.trace (star (P.atom i) * P.atomBasis j)
    rw [Module.Basis.repr_self,P.atomBasis_apply,P.atom_orthonormal]
    simp [Finsupp.single_apply,eq_comm]
  exact DFunLike.congr_fun e x

theorem atomBasis_coord (x : A) (i : I) :
    P.atomBasis.repr x i = P.fourier.symm x i * (P.weight i : ℂ) := by
  rw [P.atomBasis_repr,← star_star x,← star_mul, P.trace_positive.2.1]
  rw [star_star,P.trace_atom,star_mul',star_star,Complex.star_def,Complex.conj_ofReal]

theorem inverse_atom (i : I) :
    P.fourier.symm (P.atom i) = (P.weight i : ℂ)⁻¹ • point i := by
  rw [atom,map_smul,LinearEquiv.symm_apply_apply]

theorem inverse_atom_nonneg (i : I) : 0 ≤ P.fourier.symm (P.atom i) := by
  rw [P.inverse_atom,← Complex.ofReal_inv]
  intro j
  rw [Pi.smul_apply,smul_eq_mul]
  exact _root_.mul_nonneg (Complex.zero_le_real.mpr (inv_nonneg.mpr (P.weight_pos i).le))
    (point_nonneg i j)

theorem atomBasis_nonneg (i j k : I) :
    0 ≤ P.atomBasis.repr (P.atomBasis i * P.atomBasis j) k := by
  have h := P.schur _ _ (P.inverse_atom_nonneg i) (P.inverse_atom_nonneg j)
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply] at h
  rw [P.atomBasis_coord,P.atomBasis_apply,P.atomBasis_apply]
  exact _root_.mul_nonneg (h k) (Complex.zero_le_real.mpr (P.weight_pos k).le)

theorem trace_eq_coord (x : A) : P.trace x = P.atomBasis.repr x P.unit := by
  rw [P.atomBasis_repr,P.atom_unit,star_one,one_mul]

/-- The real nonnegative basis canonically singled out by the atom rays. -/
def fusionBasis : FusionAlgebraBasis I A where
  basis := P.atomBasis
  unit := P.unit
  basis_unit := (P.atomBasis_apply P.unit).trans P.atom_unit
  dual := P.dual
  star_basis i := by rw [P.atomBasis_apply,P.atomBasis_apply,P.atom_star]
  nonneg := P.atomBasis_nonneg
  unit_coeff i j := by
    rw [← P.trace_eq_coord,P.atomBasis_apply,P.atomBasis_apply,P.trace_positive.1,
      ← P.dual_involutive j,← P.atom_star,P.atom_orthonormal,P.dual_involutive]
    simp [eq_comm]

theorem fusionBasis_trace : P.fusionBasis.trace = P.trace :=
  LinearMap.ext fun x => (P.trace_eq_coord x).symm

end CatLib.FusionBialgebra
