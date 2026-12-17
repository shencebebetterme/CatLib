/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 08:25:26 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CentralDuality
public import CatLib.FusionCategory.Frobenius.CentralFitted

/-! # The structural lifts for the fixed product of the graded model -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.CentralLift
open CategoryTheory MonoidalCategory MonoidalOpposite FusionCenter Limits
open scoped NNReal CategoryTheory.Prod Classical
attribute [local instance] FusionCategory.center centerRigid FusionCategory.reverseTensor Abelian.hasFiniteBiproducts
  preservesBinaryBiproducts_of_preservesBinaryCoproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {C D R : Type 1}
    [Category.{0} C] [Category.{0} D] [Category.{0} R]
    [FusionCategory ℂ C] [FusionCategory ℂ D] [FusionCategory ℂ R]
    (S : DeligneTensorProduct.{0,1} ℂ D Dᴹᵒᵖ R)
    (e : D ≌ Center C) [e.functor.Linear ℂ]
    {I H : Type} {L : I → D} (P : FusionTree.Presentations ℂ (FusionTree.Exterior.line S L))
open FusionTree FusionTree.Exterior
variable [S.tensor.obj.Monoidal]
    {p : PivotalStructure D} {δ : ℂ} {ar : H → Arrow L} {w : AbsoluteValue ℂ ℝ≥0}
    {d : FusionTree I × FusionTree I → ℕ} {l : Lattice ℂ L d}
    (hp : p.IsSpherical) (hw : IsNonarchimedean w) (hz : δ ≠ 0) (hd : w δ ≤ 1)
    (h : WordLattice p δ ar w l)
open DeligneTensorProduct Functor.LaxMonoidal
attribute [local instance] fusionProductCategory
variable [BraidedCategory D] [e.functor.Braided]
    (i j : FusionTree I × FusionTree I)
local notation "T" => ofFusion ℂ C Cᴹᵒᵖ


variable {u : FusionTree I} (v : u.obj L ≅ 𝟙_ D)
    (hv : P.frame (𝟙_ R) = SumFrame.unit (unitIso S v))
    (r : PivotalStructure C) (hr : r.IsSpherical) (t : ∀ i, Partner L i)
    (ct : SumFrame.TwoSided t v ((ribbonCenterOfSpherical ℂ r hr).pullback e.functor) l w)
    (c : SumFrame.Crossings L l w)

include hv ct c in
theorem structural : Structural S (T) e P hp hw hz hd h r :=
  ⟨central S e P hp hw hz hd h c,duality S (T) e P hp hw hz hd h v hv r hr t ct⟩

end CatLib.Frobenius.CentralLift
