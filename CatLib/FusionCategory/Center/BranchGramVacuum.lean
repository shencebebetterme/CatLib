/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 17:55:43 +08:00
-/
module

public import CatLib.FusionCategory.Center.BranchGramProduct

/-! # The vacuum Gram matrix in a product presentation of a center

The normalized S-matrix fixes the multiplicities of the induced tensor unit.
For a center presented by two braided factors, this becomes a two-sided
matrix equation for the rectangular array of those multiplicities.
Symmetry alone then gives commutation with the two Gram matrices.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical Matrix
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

/-- A two-sided eigenmatrix relation for symmetric matrices implies the
commutation relation for the column Gram matrix. -/
theorem gram_commutes_of_symmetric {I J K : Type*} [Fintype I] [Fintype J] [Field K]
    {A : Matrix I I K} {S : Matrix J J K} {B : Matrix I J K} {d : K}
    (ha : Aᵀ = A) (hs : Sᵀ = S) (hd : d ≠ 0) (eq : A * B * S = d • B) :
    S * (Bᵀ * B) = Bᵀ * B * S := by
  have tr : S * Bᵀ * A = d • Bᵀ := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_smul, ha, hs, Matrix.mul_assoc]
      using congrArg Matrix.transpose eq
  apply smul_right_injective _ hd
  calc
    d • (S * (Bᵀ * B)) = S * Bᵀ * (d • B) := by rw [Matrix.mul_smul, Matrix.mul_assoc]
    _ = (S * Bᵀ * A) * B * S := by rw [← eq]; simp only [Matrix.mul_assoc]
    _ = d • (Bᵀ * B * S) := by rw [tr, Matrix.smul_mul, Matrix.smul_mul]

namespace Witt.Product
variable {X Y : Model ℂ} {D : Type 1} [Category.{0} D] [FusionCategory ℂ D]
    (w : Product X Y (center ℂ D))
local notation "I" => SimpleClass X.C
local notation "J" => SimpleClass Y.C

/-- The induced-unit column arranged in a matrix indexed by the two factors. -/
def vacuumMatrix : Matrix I J ℂ :=
  Matrix.of fun i j => (Restriction.vacuum (C := D) (w.simplePairs.1 (i,j)) : ℂ)

variable [Fintype (SimpleClass X.C)] [Fintype (SimpleClass Y.C)]
    {r : RibbonStructure X.C} {s : RibbonStructure Y.C}

/-- Center induction gives the S-matrix equation for arbitrary spherical
dimensions if the factor embeddings preserve twists. -/
theorem sMatrix_vacuum_of_twists [Fintype (SimpleClass D)]
    (p : PivotalStructure D) (hp : p.IsSpherical)
    (hr : ∀ i : I, (ribbonCenterOfSpherical ℂ p hp).θ.hom.app (w.F.obj i.rep) =
      twistScalar ℂ r i • 𝟙 _)
    (hs : ∀ j : J, (ribbonCenterOfSpherical ℂ p hp).θ.hom.app (w.G.obj j.rep) =
      twistScalar ℂ s j • 𝟙 _) :
    r.sMatrix ℂ * w.vacuumMatrix * s.sMatrix ℂ =
      (∑ i : SimpleClass D, pivotalDimension ℂ p i.rep ^ 2) • w.vacuumMatrix := by
  let := FusionCategory.center ℂ D
  let := BraidedFusionCategory.ofExisting ℂ (Center D)
  let := SimpleClass.fintype ℂ (Center D)
  let t := ribbonCenterOfSpherical ℂ p hp
  have ind : CenterTwistInducedBy p t.toBraidingTwist := centerBraidingTwist_induced p
  have nz := sphericalGlobalDimension_ne_zero p hp
  ext i j
  let e : I × J ≃ SimpleClass (Center D) := w.simplePairs.1
  have h := Restriction.s_fixed p hp t ind (e (i,j))
  simp only [centerNormalizedS, Matrix.of_apply, div_mul_eq_mul_div, ← Finset.sum_div] at h
  have raw := (div_eq_iff nz).mp h
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type] at raw
  rw [Matrix.smul_apply, smul_eq_mul, mul_comm]
  refine Eq.trans ?_ raw
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have link : t.sMatrix ℂ (e (i,j)) (e (a,b)) = r.sMatrix ℂ i a * s.sMatrix ℂ j b :=
    w.pair_sMatrix_of_twists hr hs i a j b
  rw [link, s.sMatrix_comm ℂ j b]
  change r.sMatrix ℂ i a * w.vacuumMatrix a b * s.sMatrix ℂ b j =
    r.sMatrix ℂ i a * s.sMatrix ℂ b j * w.vacuumMatrix a b
  ring

/-- The S-matrix of the second factor commutes with the Gram matrix of
the induced unit, for any positive product presentation of a center. -/
theorem sMatrix_vacuum_gram (pu : IsPseudoUnitary D)
    (hr : PositiveRibbon r) (hs : PositiveRibbon s) :
    s.sMatrix ℂ * (w.vacuumMatrixᵀ * w.vacuumMatrix) =
      w.vacuumMatrixᵀ * w.vacuumMatrix * s.sMatrix ℂ := by
  let := FusionCategory.center ℂ D
  let := BraidedFusionCategory.ofExisting ℂ (Center D)
  let := SimpleClass.fintype ℂ D
  let := SimpleClass.fintype ℂ (Center D)
  obtain ⟨p,hp,ht⟩ := exists_positive_center_pivot pu
  have nz := sphericalGlobalDimension_ne_zero p hp
  apply gram_commutes_of_symmetric (A := r.sMatrix ℂ)
    (Matrix.ext fun i j => r.sMatrix_comm ℂ j i)
    (Matrix.ext fun i j => s.sMatrix_comm ℂ j i) nz
  let := w.addF
  let := w.addG
  let := w.linF
  let := w.linG
  let := w.brF
  let := w.brG
  exact w.sMatrix_vacuum_of_twists p hp (hr.map_twist ht w.F w.ff) (hs.map_twist ht w.G w.gg)

end Witt.Product
end CatLib
