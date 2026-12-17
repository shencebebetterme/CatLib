/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankTwo.SphericalCover.Lifts

public import CatLib.FusionCategory.Center.RibbonCenter

public import CatLib.Classification.RankTwo.Center.CenterMaschke
public import CatLib.Classification.RankTwo.Indicators.IndicatorContraction
public import CatLib.TensorCategory.Ribbon.Spherical
public import CatLib.FusionCategory.Center.Balancing
public import CatLib.FusionCategory.Center.DrinfeldIsomorphism
public import CatLib.FusionCategory.Center.Pivotal
public import CatLib.FusionCategory.Center.Rigid
public import CatLib.FusionCategory.Center.TraceUnit
public import CatLib.FusionCategory.Center.Trace
public import CatLib.CategoryTheory.Monoidal.Duality.DoubleDualTensor
public import CatLib.TensorCategory.Sphericalization.SphericalTrace
public import CatLib.TensorCategory.Sphericalization.SphericalExtension
public import CatLib.TensorCategory.Ribbon.Vafa.Torsion
public import CatLib.TensorCategory.Ribbon.Vafa.Channels
public import CatLib.TensorCategory.Ribbon.Vafa.Equations
public import CatLib.FusionCategory.Grothendieck.NumberedFusionTable

/-! # The rank-two classification for pivotal complex fusion categories

A pivot is spherical in rank two. Its canonical ribbon center is fusion,
its simple twists have finite order, and the nonunit first indicator vanishes.
Together these facts exclude every coefficient greater than one.
-/

@[expose] public section
open CatLib.FusionCenter
noncomputable section
namespace CatLib.RankTwo

open CatLib CategoryTheory

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]

attribute [local instance] centerRigid

/-- The spherical pivot lifts to the canonical ribbon structure on the actual
Drinfeld center of a complex fusion category. -/
def ribbonCenterOfSpherical (p : PivotalStructure C) (h : p.IsSpherical) : RibbonStructure (Center C) :=
  FusionCenter.ribbonCenterOfSpherical ℂ p h

/-- The Grothendieck ring of a pivotal complex fusion category of rank two
is the pointed or Fibonacci based ring. The equivalence sends the distinguished
generator to the class of the nonunit simple. -/
theorem classification_of_pivotal (hr : Fintype.card (SimpleClass C) = 2) (p : PivotalStructure C) :
    ∃ (x : SimpleClass C) (n : ℕ) (e : K n ≃+* GrothendieckRing C),
      n ≤ 1 ∧ x ≠ fusionUnitClass ℂ ∧ e QuadraticAlgebra.omega = GrothendieckRing.of x.rep := by
  let r := ribbonCenterOfSpherical p (pivotal_is_spherical ℂ hr p)
  have ht : CenterTwistInducedBy p r.toBraidingTwist := centerBraidingTwist_induced p
  let := fusionCategory_center ℂ C
  let : Finite (SimpleClass (Center C)) := finite_center_simples (C := C) ℂ
  let := Fintype.ofFinite (SimpleClass (Center C))
  exact classification_of_central_twist_orders hr p r ht (Vafa.simpleTwist_isOfFinOrder ℂ r)

end CatLib.RankTwo
