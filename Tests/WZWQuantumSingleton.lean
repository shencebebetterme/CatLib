/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:44:19 +08:00
-/
import CatLib.Models.WZW.QuantumSingleton

/-! # Singleton alcoves without character or fusion hypotheses -/

open CatLib CatLib.WZW CategoryTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

example (t : DynkinType) : ModularTensorCategory ℂ (Model.quantumLevelZero t).C :=
  (Model.quantumLevelZero t).modular

example : ModularTensorCategory ℂ Model.quantumE8.C := Model.quantumE8.modular

example (a b : Weight .G₂ 0) :
    let m := Model.quantumLevelZero .G₂
    (RibbonCategory.ribbon (C := m.C)).sMatrix ℂ (m.labels a) (m.labels b) = 1 :=
  Model.quantumSingleton_normalizedS .G₂ 0 a b

example (a : Weight .E₈ 1) :
    (RibbonCategory.ribbon (C := Model.quantumE8.C)).θ.hom.app (Model.quantumE8.line a) =
      𝟙 (Model.quantumE8.line a) := by
  rw [Model.quantumE8.twist, E8LevelOne.eq_vacuum a, Weight.twist_vacuum, one_smul]

#print axioms Weight.vacuum_hasAlcoveCharacter
#print axioms DynkinType.singletonTensorClosed
#print axioms Model.ofAlcove
#print axioms Model.quantumSingleton_normalizedS
#print axioms Model.quantumLevelZero
#print axioms Model.quantumE8
