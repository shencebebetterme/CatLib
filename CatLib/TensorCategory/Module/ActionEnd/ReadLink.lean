/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 16:06:11 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.SpunFourier

/-! # Detecting copairings by their action on one strand -/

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

local notation "m" => multiply k C


variable {W : C}
def read (f : 𝟙_ C ⟶ W ⊗ A) (X : C) : X ⟶ W ⊗ X :=
  (λ_ X).inv ≫ f ▷ X ≫ (α_ W A X).hom ≫ W ◁ a X

omit [BraidedCategory C] in
theorem read_ext {f g : 𝟙_ C ⟶ W ⊗ A} (h : ∀ X, read k C f X = read k C g X) : f = g := by
  apply (regular k C).ext_left
  intro X
  apply (cancel_mono (α_ W X (Xᘁ)).inv).mp
  apply (tensorRightHomEquiv _ X (Xᘁ) _).symm.injective
  have e := h X
  unfold read at e
  rw [cancel_epi] at e
  rw [proj_act,assoc,assoc,tensorRightHomEquiv_symm_naturality,
    tensorRightHomEquiv_symm_naturality g,← id_tensorHom W,tensorRightHomEquiv_tensor,
    Equiv.symm_apply_apply,id_tensorHom,e]

omit [BraidedCategory C] in
theorem read_map (f : 𝟙_ C ⟶ W ⊗ A) (t' : A ⟶ A) (X : C) :
    read k C (f ≫ W ◁ t') X = (λ_ X).inv ≫ f ▷ X ≫ (α_ _ _ _).hom ≫ W ◁ (t' ▷ X ≫ a X) := by
  simp only [read,comp_whiskerRight,assoc,associator_naturality_middle_assoc,whiskerLeft_comp]

omit [BraidedCategory C] in
theorem read_left (f : 𝟙_ C ⟶ A ⊗ A) (g : A ⟶ W) (X : C) :
    read k C (f ≫ g ▷ A) X = read k C f X ≫ g ▷ X := by
  simp only [read,comp_whiskerRight,assoc,associator_naturality_left_assoc,whisker_exchange]

theorem read_twist (f : 𝟙_ C ⟶ W ⊗ A) (X : C) :
    read k C (f ≫ W ◁ t) X = read k C f X ≫ W ◁ θ X := by
  rw [read_map,twist_act,whiskerLeft_comp,read,assoc,assoc,assoc]

theorem read_proj (D X : C) : read k C (Q k C ≫ π D ▷ A) X = strand D X := by
  rw [read_left]
  exact insert_proj k C D X

theorem read_spun (D X : C) :
    read k C (η_ D (Dᘁ) ≫ D ◁ spun k C r (Dᘁ) ≫ (α_ _ _ _).inv) X =
      (λ_ X).inv ≫ η_ D (Dᘁ) ▷ X ≫ (α_ _ _ _).hom ≫ D ◁ θ ((Dᘁ) ⊗ X) ≫
        (α_ _ _ _).inv := by
  rw [← spun_act k C r]
  unfold read
  monoidal


theorem spun_proj (D : C) :
    Q k C ≫ (t ⊗ₘ t) ≫ π D ▷ A =
      η_ D (Dᘁ) ≫ D ◁ spun k C r (Dᘁ) ≫ (α_ _ _ _).inv := by
  apply read_ext k C
  intro X
  rw [MonoidalCategory.tensorHom_def,assoc,whisker_exchange,← comp_whiskerRight_assoc,twist_spec,
    ← assoc _ _ (_ ◁ t),read_twist,read_left,read_spun,comp_whiskerRight,← assoc (read k C _ X)]
  have i : read k C (Q k C) X ≫ π D ▷ X = strand D X := insert_proj k C D X
  rw [i,strand,r.tensor]
  let d : D ⟶ D := θ D
  let b' := (doubleBraiding (Dᘁ) X).hom
  have e : η_ D (Dᘁ) ≫ d ▷ (Dᘁ) = η_ D (Dᘁ) ≫ D ◁ θ (Dᘁ) := by
    rw [← coevaluation_comp_rightAdjointMate d,show dᘁ = θ (Dᘁ) from r.ribbon D]
  have h : (θ (Dᘁ) ▷ X) ≫ b' = b' ≫ θ (Dᘁ) ▷ X := by
    let z : Dᘁ ⟶ Dᘁ := θ (Dᘁ)
    change z ▷ X ≫ (β_ _ _).hom ≫ (β_ _ _).hom =
      ((β_ _ _).hom ≫ (β_ _ _).hom) ≫ z ▷ X
    rw [braiding_naturality_left_assoc,braiding_naturality_right,assoc]
  rw [assoc _ (θ D ▷ (Dᘁ) ▷ X)]
  change ((λ_ X).inv ≫ η_ D (Dᘁ) ▷ X ≫ (α_ _ _ _).hom ≫ D ◁ b' ≫
      (α_ _ _ _).inv) ≫ d ▷ (Dᘁ) ▷ X ≫ (D ⊗ (Dᘁ)) ◁ θ X = _
  simp only [assoc,Functor.id_obj]
  rw [← associator_inv_naturality_left_assoc,whisker_exchange_assoc,← associator_naturality_left_assoc,
    ← comp_whiskerRight_assoc,e,comp_whiskerRight,assoc]
  let z : Dᘁ ⟶ Dᘁ := θ (Dᘁ)
  erw [associator_naturality_middle_assoc D z,← whiskerLeft_comp_assoc,h,
    MonoidalCategory.tensorHom_def]
  monoidal

variable {k C} {l : obj k C ⟶ 𝟙_ C} {c : k}

theorem fourier_link (h : Invariant k C l) (hc : u ≫ l = c • 𝟙 _) :
    Q k C ≫ (t ⊗ₘ t) ≫ A ◁ (fourier k C l ≫ t) = c • Q k C := by
  apply (regular k C).ext_right
  intro D
  rw [assoc,assoc,whisker_exchange,← assoc _ _ (_ ◁ _),← assoc,spun_proj,Linear.smul_comp]
  apply read_ext k C
  intro X
  rw [read_map]
  have i := read_proj k C D X
  rw [show read k C (c • (Q k C ≫ π D ▷ A)) X = c • strand D X by
    rw [← i]
    simp only [read,MonoidalLinear.smul_whiskerRight,Linear.comp_smul,Linear.smul_comp]]
  calc
    _ = (λ_ X).inv ≫ η_ D (Dᘁ) ▷ X ≫ (α_ _ _ _).hom ≫
        D ◁ (spun k C r (Dᘁ) ▷ X ≫ (α_ _ _ _).hom ≫ (Dᘁ) ◁
          ((fourier k C l ≫ t) ▷ X ≫ a X)) ≫ (α_ _ _ _).inv := by monoidal
    _ = _ := by
      rw [spun_fourier_twist r h hc]
      simp only [MonoidalLinear.whiskerLeft_smul,Linear.smul_comp,Linear.comp_smul]
      rfl

end CatLib.AdjointEnd
