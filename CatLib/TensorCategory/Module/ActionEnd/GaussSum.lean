/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 16:01:09 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.TwistMate
public import CatLib.TensorCategory.Ribbon.Pairing

/-! # Evaluating the twisted invariant functional on an open Hopf link -/

@[expose] public section
noncomputable section
namespace CatLib.AdjointEnd
open CategoryTheory MonoidalCategory Category ActionEnd TensorFunctor MonObj
attribute [local instance] regularLinearModuleCategory Abelian.hasFiniteBiproducts
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
universe v
variable (k : Type v) [Field k] (C : Type (v+1)) [Category.{v} C] [FiniteTensorCategory k C]
local notation "A" => obj k C
local notation "U" => right k C C
local notation "I" => identity k C C
local notation "π" => projection k C
local notation "B" => Mon.X (inducedUnitAlgebra (adj k C C))

open BraidedCategory MonoidalOpposite DualModuleCategory
local notation "Z" => Mon.X (inducedUnitAlgebra (liftAdj k C C))
set_option maxRecDepth 4500

variable [BraidedCategory C]
local notation "a" => act k C
local notation "b" => slide k C
local notation "p" => insert k C

variable (r : RibbonStructure C)
local notation "t" => Iso.hom (twistOperator k C r)
local notation "u" => twistElement k C r
local notation "θ" => r.θ.hom.app

def weight (d : A ⟶ 𝟙_ C) (Y : C) : Y ⟶ Y := p Y ≫ d ▷ Y ≫ (λ_ Y).hom

theorem mate_weight (d : A ⟶ 𝟙_ C) {Y D : C} (e : Y ⊗ D ⟶ 𝟙_ C) :
    mate k C e ≫ d = weight k C d Y ▷ D ≫ e := by
  unfold mate weight
  rw [assoc,assoc,assoc,← rightUnitor_naturality,whisker_exchange_assoc]
  monoidal

variable {k C} {l : obj k C ⟶ 𝟙_ C} {c : k}

theorem close_weight (hl : Invariant k C l) (hc : u ≫ l = c • 𝟙 _) {Y D : C}
    (e : Y ⊗ D ⟶ 𝟙_ C) : close k C e (spun k C r D) ≫ l = c • e := by
  have h : spun k C r D ≫ D ◁ l = c • (ρ_ D).inv := by
    rw [spun,assoc,assoc,show (b D).hom ≫ D ◁ l = _ from hl D,← comp_whiskerRight_assoc,hc]
    simp [MonoidalLinear.smul_whiskerRight]
  unfold close
  rw [assoc,assoc,assoc,← leftUnitor_naturality,← whisker_exchange_assoc,
    ← associator_inv_naturality_right_assoc,← whiskerLeft_comp_assoc,h]
  simp only [MonoidalLinear.whiskerLeft_smul,Linear.smul_comp]
  congr 1
  monoidal

omit [BraidedCategory C] in
theorem cap_ext {Y D : C} (q : ExactPairing D Y) {f g : Y ⟶ Y}
    (e : f ▷ D ≫ q.evaluation' = g ▷ D ≫ q.evaluation') : f = g := by
  apply (cancel_mono (λ_ Y).inv).mp
  apply (tensorRightHomEquiv Y D Y _).symm.injective
  rw [tensorRightHomEquiv_symm_naturality,tensorRightHomEquiv_symm_naturality]
  have i : (tensorRightHomEquiv Y D Y _).symm (λ_ Y).inv = q.evaluation' := by
    simp only [tensorRightHomEquiv,Equiv.coe_fn_symm_mk]
    monoidal
  rw [i,e]

theorem twisted_weight (hl : Invariant k C l) (hc : u ≫ l = c • 𝟙 _) (Y : C) :
    weight k C (t ≫ l) Y = c • r.θ.inv.app Y := by
  apply (cancel_mono (r.θ.hom.app Y)).mp
  rw [Linear.smul_comp,r.θ.inv_hom_id_app]
  let q : ExactPairing (ᘁY) Y := inferInstance
  apply cap_ext q
  rw [comp_whiskerRight,assoc,← r.twist_evaluation q,MonoidalLinear.smul_whiskerRight,
    Linear.smul_comp]
  simp only [Functor.id_obj,id_whiskerRight,id_comp]
  rw [← whisker_exchange_assoc,← mate_weight,← assoc (mate k C q.evaluation'),← assoc,mate_twist,close_weight r hl hc]

end CatLib.AdjointEnd
