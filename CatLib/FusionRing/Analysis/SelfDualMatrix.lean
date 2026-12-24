/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 19:00:28 +08:00
-/
module

public import CatLib.FusionRing.Analysis.SelfDualPair

/-! # The Fourier S-matrix

Liu, Palcoux and Wu, Propositions 2.40–2.41. We use the invariant
fusion basis at arbitrary scale. Its Gram matrix changes only by
a common scalar when the pair is normalized.
-/

@[expose] public section
noncomputable section
namespace CatLib.FourierPair.SelfDual
open scoped Classical
open Matrix
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {I A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
  {P : FourierPair I A} (D : P.SelfDual)

local notation "Q" => P.canonical
local notation "b" => P.canonical.atom

theorem unitary_normalized (x y : A) :
    (Q).trace (star (D.transform x) * D.transform y) = (Q).trace (star x * y) := by
  change (((P.scale^2 * P.unitMass)⁻¹ : ℝ) : ℂ) * P.trace _ = _
  rw [D.unitary]
  rfl

theorem double_fourier (x : A) :
    P.fourier (P.dualFourier x) = (Q).contragredient x := by
  change _ = (P.scale : ℂ) • P.fourier (star ((P.scale : ℂ)⁻¹ • P.fourier.symm (star x)))
  rw [star_smul,star_inv₀,Complex.star_def,Complex.conj_ofReal,map_smul,
    smul_inv_smul₀ P.scale_ne]
  rfl

def S : Matrix I I ℂ :=
  Matrix.of fun k j => (Q).atomBasis.repr (D.transform (b j)) k

theorem S_apply (k j : I) : D.S k j = (Q).atomBasis.repr (D.transform (b j)) k := rfl

theorem S_expand (j : I) : D.transform (b j) = ∑ k, D.S k j • b k := by
  simp only [S_apply,← (Q).atomBasis_apply]
  exact ((Q).atomBasis.sum_repr _).symm

theorem S_orthogonal [DecidableEq I] (i j : I) :
    ∑ k, star (D.S k i) * D.S k j = if i = j then 1 else 0 := by
  have e := (D.unitary_normalized (b i) (b j)).trans ((Q).atom_orthonormal _ _)
  conv_lhs at e => rw [D.S_expand i]
  simp only [star_sum,star_smul,Finset.sum_mul,smul_mul_assoc,map_sum,map_smul,
    smul_eq_mul,← (Q).atomBasis_repr] at e
  exact e.trans (by by_cases h : i = j <;> simp [h])

theorem S_unitary [DecidableEq I] : D.S ∈ unitaryGroup I ℂ := by
  rw [mem_unitaryGroup_iff']
  ext i j
  rw [Matrix.mul_apply,Matrix.one_apply]
  exact D.S_orthogonal i j

theorem S_weight (k j : I) :
    (P.scale : ℂ) * D.S k j = D.toFunctions (b j) k * ((Q).weight k : ℂ) := by
  rw [D.S_apply,(Q).atomBasis_coord,D.transform_apply]
  change _ * (((P.scale : ℂ)⁻¹ • P.fourier.symm (P.fourier _)) k * _) = _
  rw [LinearEquiv.symm_apply_apply,Pi.smul_apply,smul_eq_mul,← mul_assoc,← mul_assoc,
    mul_inv_cancel₀ P.scale_ne,one_mul]

theorem S_dual (k j : I) : D.S k ((Q).dual j) = star (D.S k j) := by
  apply mul_left_cancel₀ P.scale_ne
  have e := congrArg star (D.S_weight k j)
  simp only [star_mul',Complex.star_def,Complex.conj_ofReal] at e
  rw [D.S_weight,← (Q).atom_star,map_star,Pi.star_apply]
  exact e.symm

theorem S_transpose_mul (i j : I) :
    (D.Sᵀ * D.S) i j = if i = (Q).dual j then 1 else 0 := by
  have e : (Q).dual i = j ↔ i = (Q).dual j := by
    constructor <;> rintro rfl <;> simp [(Q).dual_involutive _]
  have t := D.S_orthogonal ((Q).dual i) j
  simp only [D.S_dual,star_star,e] at t
  exact t

theorem S_mul_apply (i j : I) :
    (D.S * D.S) i j = (Q).atomBasis.repr (D.transform (D.transform (b j))) i := by
  rw [Matrix.mul_apply,D.S_expand j]
  simp only [map_sum,map_smul,Finset.sum_apply',Finsupp.smul_apply,smul_eq_mul,S_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem symmetric_iff_square :
    D.Symmetric ↔ D.S * D.S = D.Sᵀ * D.S := by
  rw [D.square_iff]
  have e (i j : I) : (D.Sᵀ * D.S) i j = (Q).atomBasis.repr ((Q).contragredient (b j)) i := by
    rw [D.S_transpose_mul,(Q).contragredient_atom,← (Q).atomBasis_apply,Module.Basis.repr_self_apply]
    simp [eq_comm]
  constructor
  · intro h
    ext i j
    rw [D.S_mul_apply,h,double_fourier,e]
  · intro h x
    rw [double_fourier,← (Q).atomBasis.sum_repr x,map_sum,map_sum,map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul,map_smul,map_smul,(Q).atomBasis_apply]
    apply congrArg
    apply (Q).atomBasis.ext_elem
    intro i
    rw [← D.S_mul_apply,h,e]

/-- The two star isomorphisms are inverse exactly when the S-matrix
is symmetric. -/
theorem symmetric_iff_matrix : D.Symmetric ↔ D.S.IsSymm := by
  rw [D.symmetric_iff_square]
  constructor
  · intro h
    have e := congrArg (fun M => M * star D.S) h
    simp only [mul_assoc,mem_unitaryGroup_iff.mp D.S_unitary,mul_one] at e
    exact e.symm
  · intro h
    rw [h.eq]

end CatLib.FourierPair.SelfDual
