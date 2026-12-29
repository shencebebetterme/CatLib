/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:38:45 +08:00
-/
module

public import CatLib.Classification.RankFive.Modular.AdjointPhases
public import CatLib.FusionCategory.Sphericalization.FiniteSearch
public import CatLib.FusionCategory.Sphericalization.SignedSymmetries
public import CatLib.TensorCategory.Ribbon.Spherical
import Mathlib.Tactic.LinearCombination

/-! # Sphericality for every categorification of the adjoint A₂ rule

The signed tensor of the normalized spherical cover has eleven
orbits of nontrivial coefficients under cyclic symmetry and duality.
Eight associativity equations force the signs to come from three
basis signs, including one common sign on the dual pair.
-/

@[expose] public section
noncomputable section
namespace CatLib.AdjointThreeFour
open CategoryTheory SignedTensorSearch IntrinsicSphericalization
open scoped Classical
set_option backward.isDefEq.respectTransparency false

private abbrev duality := RankFive.dual .adjointSU3Level4

/-- Orbit variables, in order of first occurrence in the three-index table. -/
private def tensor (a b c d e f g h i j k : ℤ) : Tensor 5 :=
  ![![![1,0,0,0,0],![0,1,0,0,0],![0,0,1,0,0],![0,0,0,1,0],![0,0,0,0,1]],
    ![![0,1,0,0,0],![1,a,b,c,c],![0,b,d,e,f],![0,c,e,g,0],![0,c,f,0,h]],
    ![![0,0,1,0,0],![0,b,d,f,e],![1,d,i,0,0],![0,f,0,0,j],![0,e,0,j,0]],
    ![![0,0,0,1,0],![0,c,f,h,0],![0,e,0,0,j],![0,0,j,0,k],![1,g,0,0,0]],
    ![![0,0,0,0,1],![0,c,e,0,g],![0,f,0,j,0],![1,h,0,0,0],![0,0,j,k,0]]]

private def Bounded (t : Tensor 5) : Prop :=
  ∀ i j k, |t i j k| ≤ (rule i j k : ℤ) ∧ t i j k ≡ (rule i j k : ℤ) [ZMOD 2]

set_option maxHeartbeats 3500000 in
private theorem shape {t : Tensor 5} (b : Bounded t) (s : BalancedCover.Symmetries 0 duality t) :
    t = tensor
      (t 1 1 1) (t 1 1 2) (t 1 1 3) (t 1 2 2) (t 1 2 3) (t 1 2 4)
      (t 1 3 3) (t 1 4 4) (t 2 2 2) (t 2 3 4) (t 3 3 4) := by
  have twice (i j k) : t i j k = t (duality k) i (duality j) := by
    have di : ∀ i, duality (duality i) = i := by decide
    simpa only [di] using (s.cycle i j k).trans (s.cycle _ _ _)
  have zero (i j k) (h : rule i j k = 0) : t i j k = 0 := by
    have := (b i j k).1
    rw [h, abs_le] at this
    omega
  funext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [tensor, Matrix.cons_val, s.leftUnit, s.rightUnit, s.pairing,
      duality, RankFive.dual, RankFive.dualIndices] <;>
    first | exact zero _ _ _ (by decide) | exact s.cycle _ _ _ | exact twice _ _ _
          | exact s.anti _ _ _ | exact (s.cycle _ _ _).trans (s.anti _ _ _)
          | exact (twice _ _ _).trans (s.anti _ _ _)

open SelfDualSphericalization (signInt)

private def basis (x y z : Bool) := ![false,x,y,z,z]

private theorem by_basis (x y z : Bool) :
    let g := signInt x
    let j := signInt y
    let c := signInt z
    let e := c*g*j
    let T := tensor (2*g) j c g e e g g j j c
    ∀ i l m, signInt (basis x y z i) * signInt (basis x y z l) * signInt (basis x y z m) *
      T i l m = rule i l m := by
  revert x y z
  decide +kernel

private theorem sign_of_sq {a : ℤ} (h : a^2 = 1) : ∃ x : Bool, a = signInt x := by
  rcases sq_eq_one_iff.mp h with rfl|rfl
  · exact ⟨false,rfl⟩
  · exact ⟨true,rfl⟩

set_option maxHeartbeats 2000000 in
private theorem reduce {a b c d e f g h i j k : ℤ}
    (m : Bounded (tensor a b c d e f g h i j k))
    (s : SignedTensorSearch.Associative (tensor a b c d e f g h i j k)) :
    Saturated rule (tensor a b c d e f g h i j k) := by
  have sq (u v w) (eq : rule u v w = 1) : (tensor a b c d e f g h i j k u v w)^2 = 1 := by
    have p := m u v w
    rw [eq,abs_le] at p
    apply sq_eq_one_iff.mpr
    unfold Int.ModEq at p
    omega
  have C : c^2 = 1 := sq 1 1 3 (by decide)
  have D : d^2 = 1 := sq 1 2 2 (by decide)
  have E : e^2 = 1 := sq 1 2 3 (by decide)
  have F : f^2 = 1 := sq 1 2 4 (by decide)
  have G : g^2 = 1 := sq 1 3 3 (by decide)
  have J : j^2 = 1 := sq 2 3 4 (by decide)
  have nz {z : ℤ} (v : z^2 = 1) : z ≠ 0 := by
    intro y
    norm_num [y] at v
  have A₁ := s 1 3 4 4
  have A₂ := s 2 2 2 3
  have A₃ := s 2 2 3 3
  have A₄ := s 2 2 3 4
  have A₅ := s 1 3 3 3
  have A₆ := s 2 3 3 3
  have A₇ := s 1 2 3 3
  have A₈ := s 1 1 3 3
  simp [Fin.sum_univ_five, tensor, Matrix.cons_val] at A₁ A₂ A₃ A₄ A₅ A₆ A₇ A₈
  have hg : h = g := by
    apply mul_left_cancel₀ (nz C)
    linear_combination A₁
  have fe : f = e := (A₂.resolve_right (nz D)).symm
  have dg : d = g := by
    apply mul_right_cancel₀ (nz G)
    linear_combination A₃ + F + J - G
  have ij : i = j := by
    rw [fe] at A₄
    apply mul_right_cancel₀ (nz J)
    linear_combination A₄ + E - J
  have ec : e = c*g*j := by
    apply mul_right_cancel₀ (nz J)
    linear_combination -A₅ - c*g*J
  have kc : k = c := by
    rw [fe, ec] at A₆
    apply mul_left_cancel₀ (nz J)
    linear_combination -A₆ + c*j*G
  have bj : b = j := by
    rw [fe, ec] at A₇
    apply mul_right_cancel₀ (nz G)
    linear_combination A₇ + g*j*C
  have ag : a = 2*g := by
    apply mul_right_cancel₀ (nz G)
    linear_combination A₈ + C + E - G
  rw [ag,bj,dg,ij,kc,hg,fe,ec]
  obtain ⟨x,rfl⟩ := sign_of_sq G
  obtain ⟨y,rfl⟩ := sign_of_sq J
  obtain ⟨z,rfl⟩ := sign_of_sq C
  exact ⟨basis x y z, by_basis x y z⟩

theorem saturation {t : Tensor 5}
    (m : ∀ i j k, |t i j k| ≤ (rule i j k : ℤ) ∧ t i j k ≡ (rule i j k : ℤ) [ZMOD 2])
    (s : BalancedCover.Symmetries 0 (RankFive.dual .adjointSU3Level4) t)
    (a : SignedTensorSearch.Associative t) : Saturated rule t := by
  have eq := shape m s
  rw [eq] at m a ⊢
  exact reduce m a

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    {e : Fin 5 ≃ SimpleClass C} (h : categoryTable ℂ e = rule)

include h

/-- Every complex categorification admits a spherical pivot. No braiding is needed. -/
theorem spherical : AdmitsSphericalStructure C := by
  let := Fintype.ofEquiv (Fin 5) e
  apply spherical_of_saturated_tensor e
  rw [h]
  obtain ⟨hu,hd⟩ := (RankFive.table_laws _).simple_labels ℂ e h
  refine saturation ?_ (BalancedCover.signed_symmetries C e hu (fun i => (hd i).symm))
    (signedTensor_assoc e)
  rw [← h]
  exact signedTensor_bounds e

/-- Hence a braided realization admits a compatible ribbon. -/
theorem ribbon [BraidedCategory C] : Nonempty (RibbonStructure C) := by
  obtain ⟨p,hp⟩ := spherical h
  exact ⟨FusionCenter.ribbonOfSphericalPivot ℂ p hp⟩

end CatLib.AdjointThreeFour
