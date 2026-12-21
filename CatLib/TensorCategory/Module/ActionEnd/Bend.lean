/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 16:10:54 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.Cubic

/-! # Turning a strand of the adjoint end -/

@[expose] public section
noncomputable section
namespace CatLib.AdjointEnd
open CategoryTheory MonoidalCategory Category ActionEnd TensorFunctor MonObj
attribute [local instance] regularLinearModuleCategory Abelian.hasFiniteBiproducts
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
universe v
variable (k : Type v) [Field k] (C : Type*) [Category.{v} C] [FiniteTensorCategory k C]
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


omit [BraidedCategory C] in
theorem cap_injective {D X : C} {f g : X ⟶ D}
    (h : (Dᘁ) ◁ f ≫ ε_ D (Dᘁ) = (Dᘁ) ◁ g ≫ ε_ D (Dᘁ)) : f = g := by
  apply (cancel_mono (ρ_ D).inv).mp
  apply (tensorLeftHomEquiv X D (Dᘁ) _).symm.injective
  rw [tensorLeftHomEquiv_symm_naturality,tensorLeftHomEquiv_symm_naturality]
  have i : (tensorLeftHomEquiv D D (Dᘁ) _).symm (ρ_ D).inv = ε_ D (Dᘁ) := by
    simp only [tensorLeftHomEquiv,Equiv.coe_fn_symm_mk]
    monoidal
  rw [i,h]

omit [BraidedCategory C] in
theorem cap_factor {D Y : C} (e : Y ⊗ D ⟶ 𝟙_ C) :
    ∃ g : Y ⟶ Dᘁ, e = g ▷ D ≫ ε_ D (Dᘁ) := by
  refine ⟨tensorRightHomEquiv Y D (Dᘁ) _ e ≫ (λ_ _).hom,?_⟩
  apply (tensorRightHomEquiv Y D (Dᘁ) _).injective
  rw [tensorRightHomEquiv_whiskerRight_comp_evaluation,assoc,Iso.hom_inv_id,comp_id]

def bend (D : C) : A ⊗ D ⟶ D :=
  tensorLeftHomEquiv _ D (Dᘁ) _
    ((α_ _ _ _).inv ≫ (β_ A (Dᘁ)).inv ▷ D ≫ a (Dᘁ) ▷ D ≫ ε_ D (Dᘁ)) ≫ (ρ_ D).hom

theorem bend_eval (D : C) :
    (Dᘁ) ◁ bend k C D ≫ ε_ D (Dᘁ) =
    (α_ _ _ _).inv ≫ (β_ A (Dᘁ)).inv ▷ D ≫ a (Dᘁ) ▷ D ≫ ε_ D (Dᘁ) := by
  let f := (α_ _ _ _).inv ≫ (β_ A (Dᘁ)).inv ▷ D ≫ a (Dᘁ) ▷ D ≫ ε_ D (Dᘁ)
  have h := (tensorLeftHomEquiv _ D (Dᘁ) _).symm_apply_apply f
  refine Eq.trans ?_ h
  change _ = (Dᘁ) ◁ tensorLeftHomEquiv _ D (Dᘁ) _ f ≫ (α_ _ _ _).inv ≫
    ε_ D (Dᘁ) ▷ _ ≫ (λ_ _).hom
  unfold bend
  dsimp only [f]
  monoidal

theorem bend_cap {D Y : C} (e : Y ⊗ D ⟶ 𝟙_ C) :
    Y ◁ bend k C D ≫ e =
    (α_ _ _ _).inv ≫ (β_ A Y).inv ▷ D ≫ a Y ▷ D ≫ e := by
  obtain ⟨g,rfl⟩ := cap_factor k C e
  rw [whisker_exchange_assoc,bend_eval,associator_inv_naturality_left_assoc,
    ← comp_whiskerRight_assoc,braiding_inv_naturality_left,comp_whiskerRight,assoc,
    ← comp_whiskerRight_assoc _ (a _),act_nat,comp_whiskerRight,assoc]

def turn : A ⟶ A := (families k C A).symm {
  app := bend k C
  naturality := by
    intro D E f
    change A ◁ f ≫ bend k C E = bend k C D ≫ f
    apply cap_injective k C
    rw [whiskerLeft_comp,assoc,bend_eval,whiskerLeft_comp,assoc,bend_cap k C (_ ◁ f ≫ _)]
    rw [associator_inv_naturality_right_assoc,whisker_exchange_assoc,whisker_exchange_assoc] }

@[reassoc]
theorem turn_act (D : C) : turn k C ▷ D ≫ a D = bend k C D := by
  rw [act_eval,turn,Equiv.apply_symm_apply]

theorem turn_twist (r : RibbonStructure C) :
    turn k C ≫ (twistOperator k C r).hom = (twistOperator k C r).hom ≫ turn k C := by
  apply act_ext k C
  intro D
  apply cap_injective k C
  let E := Dᘁ
  let d : E ⟶ E := r.θ.hom.app E
  have e : (Dᘁ) ◁ r.θ.hom.app D ≫ ε_ D (Dᘁ) = d ▷ D ≫ ε_ D (Dᘁ) :=
    r.twist_evaluation (RightRigidCategory.rightDual D).exact
  rw [comp_whiskerRight,assoc,twist_act,← assoc,turn_act,comp_whiskerRight,assoc,turn_act,
    whiskerLeft_comp,assoc,e,whiskerLeft_comp,assoc,bend_eval,
    bend_cap k C (d ▷ D ≫ ε_ D (Dᘁ)),associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight_assoc (_ ◁ _),braiding_inv_naturality_right,comp_whiskerRight,assoc,
    ← comp_whiskerRight_assoc (_ ▷ _) (a _),twist_act,comp_whiskerRight,assoc]


theorem bend_opposite {D Y : C} (e : Y ⊗ D ⟶ 𝟙_ C) :
    bend k C Y ▷ D ≫ e = (β_ Y A).inv ▷ D ≫ (α_ _ _ _).hom ≫ Y ◁ a D ≫ e := by
  have h := bend_cap k C ((β_ Y D).inv ≫ e)
  rw [braiding_inv_naturality_right_assoc,braiding_tensor_left_inv,
    braiding_inv_naturality_left_assoc (a D),braiding_tensor_right_inv] at h
  simp only [assoc] at h
  simpa only [cancel_epi] using h

end CatLib.AdjointEnd
