/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 17:17:41 +08:00
-/
import CatLib.Models.WZW

open CatLib CatLib.WZW CategoryTheory

noncomputable section

example : ModularTensorCategory ℂ (model (.A 2) 1).C := inferInstance
example : ModularTensorCategory ℂ (model .G₂ 1).C := inferInstance
example : ModularTensorCategory ℂ (model .F₄ 1).C := inferInstance
example : ModularTensorCategory ℂ (model .E₈ 1).C := inferInstance
example : ModularTensorCategory ℂ (model (.D 4) 0).C := inferInstance

example (k : ℕ) : ModularTensorCategory ℂ (Model.rankOne k).C := inferInstance
example (k : ℕ) : Model (.A 1) k := model (.A 1) k
example : Model (.A 2) 3 := model (.A 2) 3
example : Model (.C 3) 2 := model (.C 3) 2
example : Model (.B 2) 1 := model (.B 2) 1
example : Model (.D 4) 3 := model (.D 4) 3
example : Model .E₆ 3 := model .E₆ 3
example : Model .E₇ 2 := model .E₇ 2
example : Model .G₂ 2 := model .G₂ 2
example : Model .F₄ 3 := model .F₄ 3
example (k : ℕ) : ModularTensorCategory ℂ (Model.quantumB 3 k).C := inferInstance
example (k : ℕ) : ModularTensorCategory ℂ (Model.quantumD 4 k).C := inferInstance
example : Model .E₈ 2 := model .E₈ 2
example : Nat.card (SimpleClass (model .E₈ 2).C) = 3 :=
  (model .E₈ 2).rank.trans (by decide)

example (t : DynkinType) (k : ℕ) : (model? t k).isSome = true := rfl
example (t : DynkinType) (k : ℕ) : ModularTensorCategory ℂ (model t k).C := inferInstance
example (t : DynkinType) (k : ℕ) (h : (model? t k).isSome) : model t k h = model t k := rfl

example : Nat.card (SimpleClass (model (.A 2) 1).C) = 3 :=
  (model (.A 2) 1).rank.trans (by decide)

example (a : Weight .F₄ 1) :
    let m := model .F₄ 1
    (RibbonCategory.ribbon (C := m.C)).θ.hom.app (m.line a) = a.twist • 𝟙 (m.line a) :=
  (model .F₄ 1).twist a

#print axioms DynkinType.cartanFactor_apply
#print axioms DynkinType.cartanPhase_simple
#print axioms DynkinType.cartanPhase_square
#print axioms model
#print axioms Model.quantumA_normalizedS
#print axioms Model.quantumA_verlinde_finrank
#print axioms Model.quantumB
#print axioms Model.quantumB_normalizedS
#print axioms Model.quantumB_verlinde_finrank
#print axioms Model.quantumD
#print axioms Model.quantumD_normalizedS
#print axioms Model.quantumD_verlinde_finrank
#print axioms Model.quantumC
#print axioms Model.quantumC_normalizedS
#print axioms Model.quantumC_verlinde_finrank
#print axioms Model.quantumE6
#print axioms Model.quantumE7
#print axioms Model.quantumF4
#print axioms Model.quantumG2
#print axioms Model.rank
#print axioms model?_eq_some
#print axioms DynkinType.character_of_weights
#print axioms DynkinType.pivotalDim_eq_qdim
#print axioms A1.verlinde_finrank
#print axioms ALevelOne.twist_eq_weight
#print axioms G2LevelOne.verlinde_finrank
#print axioms F4LevelOne.verlinde_finrank
