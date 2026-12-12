module

public import CatLib.TQFT.LinkScalar
public import CatLib.FusionCategory.Center.Fusion
public import CatLib.FusionCategory.Center.ProjectiveCongruence
public import CatLib.FusionCategory.Center.ModularDescent

/-!
# Which diagram represents the torus generators?

In the projective action on simple labels, CatLib chooses the positive
Hopf link for `S` and the inverse twist for `T`. For the linear action of
a spherical center, the denominator is the dimension of the input category.
See Bakalov–Kirillov, *Lectures on Tensor Categories and Modular Functors*,
§3.1, with the orientation change in `LinkDiagram.scalar_hopf_reversed`.
-/

@[expose] public section
noncomputable section
open CategoryTheory MonoidalCategory
open scoped Classical MatrixGroups
namespace CatLib.TQFT.LinkDiagram
open FusionCenter CongruenceProjection
set_option backward.isDefEq.respectTransparency false

section Projective
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [BraidedCategory C]
    [Fintype (SimpleClass C)] (r : RibbonStructure C)
local notation "L" => SimpleClass C
local notation "colors" => (fun i : L => SimpleClass.rep i)

/-- The chosen representative of projective `S` has entries `RT(Hopf⁺(i,j))`. -/
theorem projectiveS_entry (hm : r.IsModular ℂ) (i j : L) :
    (ribbonHopfGL r hm).val i j = scalar ℂ colors r (hopf (.of (.up i)) (.of (.up j))) :=
  (scalar_hopf ℂ r i j).symm

/-- The diagonal of projective `T` is the ratio of the `−1`-framed loop
to the zero-framed loop. The simple dimension in the denominator is nonzero. -/
theorem projectiveT_entry (i : L) :
    (ribbonTranslationGL r).val i i =
      scalar ℂ colors r (unknot i (-1)) / scalar ℂ colors r (unknot i 0) := by
  change Matrix.diagonal (fun j => (twistScalar ℂ r j)⁻¹) i i = _
  rw [Matrix.diagonal_apply_eq, scalar_unknot, scalar_loop, zpow_neg_one,
    mul_div_cancel_right₀ _ (ribbonDimension_ne_zero r i)]

end Projective

section Center
attribute [local instance] centerRigid
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    [Fintype (SimpleClass (Center C))] (p : PivotalStructure C) (hs : p.IsSpherical)
    (r : RibbonStructure (Center C)) (ht : CenterTwistInducedBy p r.toBraidingTwist)
local notation "L" => SimpleClass (Center C)

/-- In the actual linear representation on the center,
`(ρ(S)eᵢ)ⱼ = RT(Hopf⁺(i,j)) / dim(C)`. -/
theorem centerS_entry (i j : L) :
    letI := FusionCategory.center ℂ C
    centerModularRepresentation p hs r ht ModularGroup.S (basisVector i) j =
      scalar ℂ (fun a : L => a.rep) r (hopf (.of (.up i)) (.of (.up j))) /
        (∑ a : SimpleClass C, pivotalDimension ℂ p a.rep ^ 2) := by
  let := FusionCategory.center ℂ C
  rw [scalar_hopf]
  exact (exists_center_modular_representation p hs r ht).choose_spec.1 i j

end Center
end CatLib.TQFT.LinkDiagram
