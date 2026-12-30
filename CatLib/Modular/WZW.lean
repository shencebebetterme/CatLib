/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:12:59 +08:00
-/
module

public import CatLib.Modular.WZW.Representations
public import CatLib.Modular.WZW.HighestQuotient
public import CatLib.Modular.WZW.WeightPivotal
public import CatLib.Modular.WZW.CartanConjugation
public import CatLib.Modular.WZW.RootFactor
public import CatLib.Modular.WZW.LongestA1
public import CatLib.Modular.WZW.TripleEdgeAction
public import CatLib.Modular.WZW.AlcoveSemisimple
public import CatLib.Modular.WZW.AllTypes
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
public import CatLib.Modular.WZW.OddOrthogonal.Separation
public import CatLib.Modular.WZW.TwistOrder
public import CatLib.Modular.WZW.Multiplicity
public import CatLib.Modular.WZW.FromBalancing
public import CatLib.Modular.WZW.Fusion
public import CatLib.Modular.WZW.AffineRacah
public import CatLib.Modular.WZW.TiltingSpecialization
public import CatLib.Modular.WZW.WeylFiltration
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

For every simple type and level, `t.modular k` is the modular tensor
category on `(t.survivingClosed k).Supported`. The character theorem
`t.characters a` and dimension theorem `t.quantum_dimension h a` identify
the Kac–Peterson matrix and the fusion coefficients. In particular,
`t.verlinde_nat k a b c` gives nonnegative integrality.
For labelled categories and the comparison theorems, import
`CatLib.Models.WZW` and use `CatLib.WZW.quantumModel t k`.
-/
