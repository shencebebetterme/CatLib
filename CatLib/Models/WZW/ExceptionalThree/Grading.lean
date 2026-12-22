/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 03:57:58 +08:00
-/
module

public import CatLib.Models.WZW.ExceptionalThree.Witness
public import CatLib.Models.WZW.ExceptionalThree.Unique
public import CatLib.FusionCategory.CentralImage.Image
public import CatLib.FusionCategory.Grading.IndexTwoEmbedding

/-! # Reconstruction of the neutral component of the Izumi–Xu extension -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.ExceptionalThree
open CategoryTheory MonoidalCategory Limits FusionCenter
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1300000
open scoped Classical
open MonoidalLinear Category
set_option synthInstance.maxSize 4096
attribute [local instance] xuFusion
local instance : RigidCategory IX := xuFusion.rigid
open Finset

abbrev Parity := Multiplicative (ZMod 2)

variable {V : Type 1} [Category.{0} V] [FusionCategory ℂ V]
    (p : Witt.Product ambient four (Witt.center ℂ V))

theorem xu_dim : fusionGlobalFPDim (C:=IX) ℂ = 3*(2+δ) := by
  have h := centerA.globalFPDim.trans (globalFPDim_center (C:=IX) ℂ)
  rw [global,sl3_dim] at h
  have hp : 0 < 3*(2+δ) := by unfold δ; positivity
  nlinarith [one_le_fusionGlobalFPDim ℂ IX]

include p in
theorem witness_dim : fusionGlobalFPDim (C:=V) ℂ = 6*(2+δ) := by
  have h := p.globalFPDim.trans (globalFPDim_center (C:=V) ℂ)
  rw [global,SlTwo.SU2.Four.total] at h
  have hp : 0 < 6*(2+δ) := by unfold δ; positivity
  nlinarith [one_le_fusionGlobalFPDim ℂ V]

include p in
theorem witness_embedding :
    ∃ G : IX ⥤ V, G.Additive ∧ G.Linear ℂ ∧ Nonempty G.Monoidal ∧ Nonempty G.FullyFaithful := by
  let := comm
  have h : fusionGlobalFPDim (C:=V) ℂ < fusionGlobalFPDim (C:=S) ℂ := by
    rw [witness_dim p,global]
    have : 0 < δ := by unfold δ; positivity
    nlinarith
  let : (show S ⥤ Center V from p.F).Braided := p.brF
  let : (show S ⥤ Center V from p.F).Linear ℂ := p.linF
  let : (show S ⥤ Center V from p.F).Additive := p.addF
  exact (TensorFunctor.UnitCrossing.lift (show S ⥤ Center V from p.F)).embedding ℂ (p.F ⋙ Center.forget V)
    A₁ h etale_dichotomy

include p in
theorem witness_grading [Fintype (SimpleClass V)] :
    ∃ (G : IX ⥤ V) (γ : FusionGrading ℂ V Parity),
      G.Additive ∧ G.Linear ℂ ∧ Nonempty G.Monoidal ∧ Nonempty G.FullyFaithful ∧
      γ.IsFaithful ∧ γ.component ℂ V 1 = G.essImage := by
  obtain ⟨G,b,l,⟨m⟩,⟨f⟩⟩ := witness_embedding p
  have h : fusionGlobalFPDim (C:=V) ℂ = 2*fusionGlobalFPDim (C:=IX) ℂ := by
    rw [witness_dim p,xu_dim]
    ring
  obtain ⟨γ,r,t⟩ := FusionImage.index_two_grading G f h
  exact ⟨G,γ,b,l,⟨m⟩,⟨f⟩,r,t⟩

end CatLib.WZW.ExceptionalThree
