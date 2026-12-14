module

public import CatLib.Modular.WZW.Representations
public import CatLib.Modular.WZW.HighestQuotient
public import CatLib.Modular.WZW.WeightPivotal
public import CatLib.Modular.WZW.CartanConjugation
public import CatLib.Modular.WZW.RootFactor
public import CatLib.Modular.WZW.LongestA1
public import CatLib.Modular.WZW.LongestAction
public import CatLib.Modular.WZW.LongestHexagon
public import CatLib.Modular.WZW.RootBraiding
public import CatLib.Modular.WZW.RankOneSpherical
public import CatLib.Modular.WZW.Spherical
public import CatLib.Modular.WZW.ProjectedTwist
public import CatLib.Modular.WZW.TypeOne
public import CatLib.Modular.WZW.A1Dual
public import CatLib.Modular.WZW.A1FusionStep
public import CatLib.Modular.WZW.Premodular
public import CatLib.Modular.WZW.MinusculeTensor
public import CatLib.Modular.WZW.GlobalDimension
public import CatLib.Modular.WZW.TwistOrder
public import CatLib.Modular.WZW.Multiplicity
public import CatLib.Modular.WZW.FromBalancing
public import CatLib.Modular.WZW.Fusion
public import CatLib.TensorCategory.Ribbon.GeneratorResolution

/-! # WZW data and the quantum-group construction

For `t : CatLib.WZW.DynkinType` and `k : ℕ`, use `Weight t k` for the
integrable labels, `t.normalizedS k` for the Kac–Peterson matrix,
`t.twistMatrix k` for the conformal twists, and `t.verlinde k` for the
structure constants. The specialization `t.restricted k` acts on the
ambient tensor category `t.Representations k`. Use `t.WeightModules k` for
the spherical category of graded modules and `t.TypeOneModules k` for
the full toral character condition. `Weight.alcoveModule`
constructs the unique simple graded highest module for each label in
every type. The rank-one braiding is `DynkinType.braidingA1`.
For `h : t.LongestAction k`, `h.cactus.good.FullSubcategory` is braided
and contains every alcove module. Use `t.longestAction_simply_laced` in
all types A, D and E.

`modularOfAlcove` and `modularOfBalancing` construct the modular tensor
category of a tilting family given the representation-theoretic inputs.
For concrete categories, import `CatLib.Models.WZW`. In type A₁,
`Model.quantumRankOne k` is built from the graded trace quotient.
-/
