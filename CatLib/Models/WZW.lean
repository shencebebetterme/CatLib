/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:12:59 +08:00
-/
module

public import CatLib.Modular.WZW
public import CatLib.Models.WZW.A1QuantumModel
public import CatLib.Models.WZW.ADE
public import CatLib.Models.WZW.AlcoveFusion
public import CatLib.Models.WZW.TracePairing
public import CatLib.Models.WZW.WeylLift
public import CatLib.Models.WZW.QuantumSingleton
public import CatLib.Models.WZW.Metaplectic.Anyons
public import CatLib.Models.WZW.OddOrthogonal.Ising
public import CatLib.Models.WZW.SymplecticFour.Anisotropy
public import CatLib.Models.WZW.SymplecticFour.Branching
public import CatLib.Models.WZW.SymplecticFour.SpinExtension

/-! # Concrete modular categories in WZW conventions

`CatLib.WZW.W t k` is the modular tensor category of
`CatLib.WZW.quantumModel t k` for any simple Dynkin type and level.
Its category, simple classes and conformal twists are packaged in
`CatLib.WZW.Model`. The theorems `quantumModel_normalizedS`,
`quantumModel_labels_charge` and `quantumModel_verlinde_finrank`
compare the categorical data with the Dynkin formulas.

`CatLib.WZW.model t k` selects an explicit presentation for A₁,
level zero and certain level-one cases. In all other cases it uses
`quantumModel t k`. Use the namespaces `CatLib.WZW.A1`, `ALevelOne`,
`LevelZero`, `E8LevelOne`, `F4LevelOne` and `G2LevelOne` for those
explicit tensor product calculations.
-/
