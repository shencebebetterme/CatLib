module

public import CatLib.Modular.WZW.Representations
public import CatLib.Modular.WZW.HighestQuotient
public import CatLib.Modular.WZW.WeightPivotal
public import CatLib.Modular.WZW.CartanConjugation
public import CatLib.Modular.WZW.RootFactor
public import CatLib.Modular.WZW.Longest
public import CatLib.Modular.WZW.RootBraiding
public import CatLib.Modular.WZW.RankOneSpherical
public import CatLib.Modular.WZW.Spherical
public import CatLib.Modular.WZW.G2Realizable
public import CatLib.Modular.WZW.ClassicalHighest
public import CatLib.Modular.WZW.ExceptionalRealizable
public import CatLib.Modular.WZW.HighestRankOneTrace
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
the pivotal tensor category with integral weights. `Weight.simpleModule`
constructs the unique simple graded highest module for a realizable label.
`Weight.realizable_classical` covers all levels and classical families.

`modularOfAlcove` and `modularOfBalancing` construct the modular tensor
category of a tilting family given the representation-theoretic inputs.
For concrete categories, import `CatLib.Models.WZW`.
-/
