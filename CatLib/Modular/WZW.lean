module

public import CatLib.Modular.WZW.Representations
public import CatLib.Modular.WZW.HighestQuotient
public import CatLib.Modular.WZW.WeightPivotal
public import CatLib.Modular.WZW.CartanConjugation
public import CatLib.Modular.WZW.RootFactor
public import CatLib.Modular.WZW.LongestA1
public import CatLib.Modular.WZW.TripleEdgeAction
public import CatLib.Modular.WZW.AlcoveSemisimple
public import CatLib.Modular.WZW.AlcoveVerlinde
public import CatLib.Modular.WZW.TypeADimension
public import CatLib.Modular.WZW.TypeBClosure
public import CatLib.Modular.WZW.TypeCClosure
public import CatLib.Modular.WZW.TypeDClosure
public import CatLib.Modular.WZW.TypeE6Closure
public import CatLib.Modular.WZW.TypeE7Closure
public import CatLib.Modular.WZW.TypeFClosure
public import CatLib.Modular.WZW.TypeGClosure
public import CatLib.Modular.WZW.FundamentalSeparation
public import CatLib.Modular.WZW.LongestModular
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
In every simple type, `h := t.longestAction k` gives a braided category
`h.Modules` containing each alcove module `h.line a`. The central operator
`h.loop` evaluates the actual weight character. For lines with the Weyl
character, `h.hopfLink` computes the Kac–Peterson pairing. Tensor closure
of these lines in the ribbon trace quotient gives the modular structure
`DynkinType.LongestAction.TensorClosed.modular`.

`modularOfAlcove` and `modularOfBalancing` construct the modular tensor
category of a tilting family given the representation-theoretic inputs.
The four classical series (`TypeA.modular` through `TypeD.modular`) need
only the rank bound and the level. `TypeE6.modular`, `TypeE7.modular`,
`TypeF.modular` and `TypeG.modular` cover the indicated types at every level. The character and dimension proofs identify
the actual S-matrix and fusion coefficients via `AlcoveVerlinde`.
For concrete categories with labels and lines, import `CatLib.Models.WZW`.
-/
