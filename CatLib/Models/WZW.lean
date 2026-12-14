module

public import CatLib.Modular.WZW
public import CatLib.Models.WZW.A1QuantumModel
public import CatLib.Models.WZW.QuantumSingleton

/-! # Concrete modular categories in WZW conventions

Use the namespaces `CatLib.WZW.A1`, `ALevelOne`, `LevelZero`,
`E8LevelOne`, `F4LevelOne` and `G2LevelOne` for their respective
categories, simple labels, and tensor product calculations.
Use `Model.quantumA`, `Model.quantumB`, `Model.quantumC` and `Model.quantumD`
for the quantum-group construction at every level. All have normalized S and
Verlinde comparison theorems. `Model.quantumE6 k`, `Model.quantumE7 k`,
`Model.quantumF4 k` and `Model.quantumG2 k` give the same results for the
corresponding exceptional types. `Model.quantumRankOne` also gives a direct
construction using the rank-one tensor rule.
`Model.ofAlcove` takes Weyl characters and tensor closure in every type.
`Model.quantumLevelZero` and `Model.quantumE8` specialize it unconditionally.
-/
