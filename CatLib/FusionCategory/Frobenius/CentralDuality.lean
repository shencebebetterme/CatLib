/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 08:22:22 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PureDualLift
public import CatLib.FusionCategory.Frobenius.TurnBounds
public import CatLib.FusionCategory.Frobenius.TurnProduct

/-! # Marked duality for the two copies of the forgetful functor -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.CentralLift
open CategoryTheory MonoidalCategory MonoidalOpposite FusionCenter Limits
open scoped NNReal CategoryTheory.Prod Classical
attribute [local instance] FusionCategory.center centerRigid FusionCategory.reverseTensor Abelian.hasFiniteBiproducts
  preservesBinaryBiproducts_of_preservesBinaryCoproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {C D E R : Type 1}
    [Category.{0} C] [Category.{0} D] [Category.{0} E] [Category.{0} R]
    [FusionCategory ℂ C] [FusionCategory ℂ D] [FusionCategory ℂ E] [FusionCategory ℂ R]
    (S : DeligneTensorProduct.{0,1} ℂ D Dᴹᵒᵖ R)
    (T : DeligneTensorProduct.{0,1} ℂ C Cᴹᵒᵖ E)
    (e : D ≌ Center C) [e.functor.Linear ℂ]
    {I H : Type} {L : I → D} (P : FusionTree.Presentations ℂ (FusionTree.Exterior.line S L))
open FusionTree FusionTree.Exterior
variable [S.tensor.obj.Monoidal]
    {p : PivotalStructure D} {δ : ℂ} {ar : H → Arrow L} {w : AbsoluteValue ℂ ℝ≥0}
    {d : FusionTree I × FusionTree I → ℕ} {l : Lattice ℂ L d}
    (hp : p.IsSpherical) (hw : IsNonarchimedean w) (hz : δ ≠ 0) (hd : w δ ≤ 1)
    (h : WordLattice p δ ar w l)

open Functor.LaxMonoidal Functor.Monoidal SumFrame
variable {u : FusionTree I} (v : u.obj L ≅ 𝟙_ D)
    (i j : FusionTree I × FusionTree I)

local notation "Δ" => Functor.OplaxMonoidal.δ
local notation "H₀" => Functor.OplaxMonoidal.η
variable [T.tensor.obj.Monoidal] [BraidedCategory D] [e.functor.Braided]
    (hv : P.frame (𝟙_ R) = SumFrame.unit (unitIso S v))
local notation "G" => ExteriorFunctor.functor S T (base e)
local notation "Fc" => CategoryTheory.Functor.prod (base e) (reversedFunctor (base e))
local notation "nn" => CentralLift.norm S P hp hw hz hd h

open PivotalTransport
variable (r : PivotalStructure C) (hr : r.IsSpherical) (t : ∀ i, Partner L i)
    (ct : TwoSided t v ((ribbonCenterOfSpherical ℂ r hr).pullback e.functor) l w)

include hv ct

theorem dual_pair :
    ∃ z, SourceMark.DualMaps nn (delignePivotal ℂ T r) (pureMark S T e P i) z := by
  let j := ((t i.1).word,(t i.2).word)
  let a := (t i.1).duality
  let b := (t i.2).duality
  let s := (ribbonCenterOfSpherical ℂ r hr).pullback e.functor
  let q := push T.tensor.obj (push (Fc) (PivotalTransport.pair (turn s a) (reverse (turn s b))))
  refine SourceMark.dual_of_pairing nn (delignePivotal ℂ T r) _ q (pureMark S T e P j)
    (turn_product T r e hr a b) ?_ ?_ ?_
  · exact pure_cup S T e P hp hw hz hd h v i j hv _ _ (ct.cup i.1) (ct.reverseCup i.2)
  · exact pure_cap S T e P hp hw hz hd h v j i hv _ _ (ct.eval i.1) (ct.reverseEval i.2)
  · exact pure_cap S T e P hp hw hz hd h v i j hv _ _ (ct.reverseEval i.1) (ct.eval i.2)

theorem duality :
    ∃ z : SourceMark.Dual (forget S T e P),
      SourceMark.Cups nn z ∧ SourceMark.Pivotal nn z (delignePivotal ℂ T r) :=
  SourceMark.duality_of_blocks (unitSums S P hp hw hz hd h) (hasSums S P hp hw hz hd h)
    (covers S T e P hp hw hz hd h)
    (fun i => dual_pair S T e P hp hw hz hd h v i hv r hr t ct)

end CatLib.Frobenius.CentralLift
