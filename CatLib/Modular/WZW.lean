module

public import CatLib.Modular.WZW.Representations
public import CatLib.Modular.WZW.HighestQuotient
public import CatLib.Modular.WZW.CartanFactor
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
ambient tensor category `t.Representations k`.

`modularOfAlcove` and `modularOfBalancing` construct the modular tensor
category of a tilting family given the representation-theoretic inputs.
For concrete categories, import `CatLib.Models.WZW`.
-/
