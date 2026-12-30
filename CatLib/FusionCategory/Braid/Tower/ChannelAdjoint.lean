/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:20:27 +08:00
-/
module

public import CatLib.FusionCategory.Braid.Tower.TwoChannel
public import CatLib.TensorCategory.Unitary.Contravariant
public import CatLib.CategoryTheory.Monoidal.ArtinBraid
import Mathlib.Tactic.LinearCombination

/-! # Unitary crossings for nondegenerate forms

A self-adjoint idempotent with phases on its image and kernel gives
a unitary operator even when positivity has yet to be proved.
This property passes to a crossing of the last two strands.
-/

@[expose] public section
noncomputable section
namespace CatLib.BraidTower
open CategoryTheory Category MonoidalCategory ArtinBraid
open scoped ComplexConjugate
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
  {D : ContravariantTensor C} {X Y : C} {p : D.Form X}

/-- A two-channel operator is unitary when both eigenvalues have norm one. -/
theorem twoChannel.unitary {a b : ℂ} {P : X ⟶ X} {U : X ≅ X}
    (h : U.hom = twoChannel a b P) (proj : P ≫ P = P) (adj : D.adj p p P = P)
    (left : ‖a‖ = 1) (right : ‖a + b‖ = 1) : D.adj p p U.hom = U.inv := by
  have one (c : ℂ) (hc : ‖c‖ = 1) : c * conj c = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,hc,one_pow,Complex.ofReal_one]
  have l := one _ left
  have r := one _ right
  rw [map_add] at r
  apply (cancel_epi U.hom).mp
  rw [Iso.hom_inv_id,h,twoChannel,D.adj_add,D.adj_smul,D.adj_smul,adj,D.adj_id]
  simp only [Preadditive.add_comp,Preadditive.comp_add,Linear.smul_comp,
    Linear.comp_smul,proj,id_comp,comp_id]
  linear_combination (norm := module) l • 𝟙 X + r • P - l • P

/-- Extending a unitary crossing over one preceding strand preserves
unitarity, including the change of parentheses. -/
theorem lastCrossing_unitary [BraidedCategory C] (q : D.Form Y)
    (u : D.adj (D.tensor p p) (D.tensor p p) (β_ X X).hom = (β_ X X).inv) :
    D.adj (D.tensor (D.tensor q p) p) (D.tensor (D.tensor q p) p)
      (lastCrossing X Y).hom = (lastCrossing X Y).inv := by
  have assoc := D.adj_associator q p p
  simp only [lastCrossing,Iso.trans_hom,Iso.trans_inv,Iso.symm_hom,Iso.symm_inv,
    whiskerLeftIso_hom,whiskerLeftIso_inv]
  rw [D.adj_comp _ (D.tensor q (D.tensor p p)),D.adj_comp _ (D.tensor q (D.tensor p p)),
    assoc,D.adj_inv assoc,← id_tensorHom,D.adj_tensor,D.adj_id,u,id_tensorHom,Category.assoc]

end CatLib.BraidTower
