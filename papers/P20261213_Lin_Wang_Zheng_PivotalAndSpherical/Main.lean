/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import CatLib.FusionCategory.Center.PivotalGaussSums
public import CatLib.TensorCategory.Pivotal.Hierarchy
public import CatLib.TensorCategory.Semisimple.FusionConstructors
public import papers.P20261213_Lin_Wang_Zheng_PivotalAndSpherical.Impl.Obstruction
public import papers.P20261213_Lin_Wang_Zheng_PivotalAndSpherical.Impl.Quarter
public import papers.P20261213_Lin_Wang_Zheng_PivotalAndSpherical.Impl.Symplectic

/-! # Pivotal and spherical structures on fusion categories

Hanlin Lin, Yilong Wang and Hao Zheng, [Hexagon 2612.01691v2](https://hexagonmath.org/pdf/2612.01691v2),
§§1–3. The symplectic example is in `Impl.Symplectic`
and the order-four construction in `Impl.Quarter`.
The spin construction of the adjoint vacuum algebra supplies the center
realization in Theorem 2.1. Its order-four cover gives Corollary 3.2.

The paper writes the half-braiding of `Y` as `X ⊗ Y ≅ Y ⊗ X`. This is the
inverse of `Y.2.β X` in CatLib. Thus the paper uses the reversed braiding on
`Center C`. Its twist, computed with the same pivot, is `θ(Xᘁ)⁻¹` in terms
of CatLib's twist. The comparison is `reversePivotalTwistScalar_eq`.

The proof evaluates the inverse twist on central induction. The slope
`dᴸ / dᴿ` acts by a scalar on the restriction of each central simple, so
either trace gives the same first moment. Summing over the inducing
simples leaves the unit contribution. Conjugation gives the other sign.
-/

@[expose] public section
noncomputable section
namespace CatLib.LinWangZheng
open CategoryTheory MonoidalCategory FusionCenter
attribute [local instance] centerRigid

/-- The paper calls the dual in `η_ X (Xᘁ)` a left dual. Its `dᴿ(X)` is
the trace of the pivot on `X`, CatLib's left pivotal dimension. -/
abbrev R : PivotalSide := .left

/-- The other dimension is `dᴸ(X) = dᴿ(Xᘁ)`. -/
abbrev L : PivotalSide := .right

/-- Theorem 1.1. For `a,b ∈ {L,R}` and either sign,
`∑ X ∈ Irr(Z(C)), dᵃ(X) * dᵇ(X) * θ(X) ^ ε = ∑ i ∈ Irr(C), dᴸ(i) * dᴿ(i)`. -/
theorem theorem_1_1 (C : Type*) [Category* C] [PivotalFusionCategory ℂ C]
    (a b : PivotalSide) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    letI := FusionCategory.center ℂ C
    letI := SimpleClass.fintype ℂ C
    letI := SimpleClass.fintype ℂ (Center C)
    let j := PivotalCategory.pivotal (C := C)
    let d := fun (c : PivotalSide) (X : SimpleClass (Center C)) => c.dim ℂ (centerPivotal j) X.rep
    let θ := reversePivotalTwistScalar ℂ (centerPivotal j)
    ∑ X, d a X * d b X * θ X ^ ε =
      ∑ i : SimpleClass C, L.dim ℂ j i.rep * R.dim ℂ j i.rep := by
  let := FusionCategory.center ℂ C
  let := SimpleClass.fintype ℂ C
  let := SimpleClass.fintype ℂ (Center C)
  let j := PivotalCategory.pivotal (C := C)
  refine (pivotal_center_gaussSum_reverse j a b ε hε).trans ?_
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end CatLib.LinWangZheng
