/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 14:21:16 +08:00
-/
module

public import CatLib.FusionCategory.Center.RibbonGenerators

/-! # Verlinde's formula for a spherical Drinfeld center

The normalized Hopf matrix is unitary. Its columns diagonalize multiplication
in the Grothendieck ring, which gives the actual tensor multiplicities from
the normalized entries. See EGNO, *Tensor Categories*, formula (3.1.30).
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter
open CategoryTheory Matrix
open scoped ComplexConjugate Classical
attribute [local instance] centerRigid
variable {C : Type*} [Category* C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory ℂ C] [Fintype (SimpleClass C)]
  [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
  (p : PivotalStructure C) (hs : p.IsSpherical) (r : RibbonStructure (Center C))
  (ht : CenterTwistInducedBy p r.toBraidingTwist)
local notation "L" => SimpleClass (Center C)
local notation "D" => ∑ i : SimpleClass C, pivotalDimension ℂ p (SimpleClass.rep i) ^ 2
local notation "S" => centerNormalizedS p r
local notation "d" => ribbonSimpleDimension r
include hs ht

/-- Verlinde's formula Nᵢⱼᵐ = ∑ₐ Sᵢₐ Sⱼₐ conj(Sₘₐ) / (dₐ/D) for the normalized
center matrix, where D is the spherical dimension of the original category. -/
theorem center_verlinde (i j m : L) :
    (fusionMultiplicity ℂ i.rep j.rep m.rep : ℂ) =
      ∑ a : L, S i a * S j a * conj (S m a) / (d a / D) := by
  let N (l : L) : ℂ := fusionMultiplicity ℂ i.rep j.rep l.rep
  have symm (x y : L) : S x y = S y x :=
    congrArg (· / D) (r.sMatrix_comm ℂ x y)
  have orth (l : L) : ∑ a : L, conj (S m a) * S l a = if m=l then 1 else 0 := by
    have eq := congrArg (fun A : Matrix L L ℂ => A m l) (centerNormalizedS_unitary p hs r ht)
    rw [← Matrix.one_apply]
    refine Eq.trans ?_ eq
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro a _
    rw [Matrix.conjTranspose_apply,Complex.star_def,symm m a,symm l a]
  have product (a : L) : S i a * S j a / (d a / D) = ∑ l, N l * S l a := by
    change (r.sMatrix ℂ i a / D) * (r.sMatrix ℂ j a / D) / (d a / D) =
      ∑ l, N l * (r.sMatrix ℂ l a / D)
    rw [div_mul_div_comm,r.sMatrix_comm ℂ j a,sMatrix_product,
      Finset.sum_div,Finset.sum_div]
    have dn := ribbonSimpleDimension_ne_zero r a
    have nz := sphericalGlobalDimension_ne_zero p hs
    apply Finset.sum_congr rfl
    intro l _
    dsimp only [N]
    field_simp
  symm
  calc
    _ = ∑ a : L, ∑ l : L, N l * (conj (S m a) * S l a) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [mul_div_right_comm,product,Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by ring
    _ = N m := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum,orth]
      simp

end CatLib.FusionCenter
