/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 16:26:11 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.EndCoalgebra

/-! # The line of invariant forms -/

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


local notation "a" => act k C
local notation "b" => slide k C
local notation "p" => insert k C

local notation "Δ" => coproduct k C
local notation "i" => unit k C
local notation "j" => augment k C

local notation "m" => multiply k C
variable {k C} {l w : obj k C ⟶ 𝟙_ C}

theorem represent_form (hh : PerfectEvaluation (m ≫ l)) (w : A ⟶ 𝟙_ C) :
    ∃ d : 𝟙_ C ⟶ A, d ▷ A ≫ m ≫ l = (λ_ A).hom ≫ w := by
  obtain ⟨q,hq⟩ := hh.pairing
  let h := tensorRightHomEquiv (𝟙_ C) A A (𝟙_ C)
  refine ⟨h ((λ_ A).hom ≫ w) ≫ (λ_ A).hom,?_⟩
  rw [← hq]
  let f := h ((λ_ A).hom ≫ w)
  have e := h.symm_apply_apply ((λ_ A).hom ≫ w)
  refine Eq.trans ?_ e
  change (f ≫ (λ_ _).hom) ▷ A ≫ q.evaluation' =
    f ▷ A ≫ (α_ _ _ _).hom ≫ _ ◁ q.evaluation' ≫ (ρ_ _).hom
  monoidal

theorem form_ext (hh : PerfectEvaluation (m ≫ l)) {X Y : C} {f w' : X ⟶ Y ⊗ A}
    (e : f ▷ A ≫ (α_ _ _ _).hom ≫ Y ◁ (m ≫ l) ≫ (ρ_ Y).hom =
      w' ▷ A ≫ (α_ _ _ _).hom ≫ Y ◁ (m ≫ l) ≫ (ρ_ Y).hom) : f = w' := by
  obtain ⟨q,hq⟩ := hh.pairing
  apply (tensorRightHomEquiv _ A A _).symm.injective
  rw [← hq] at e
  exact e

theorem central_element (hl : Invariant k C l) (hh : PerfectEvaluation (m ≫ l))
    (hw : Invariant k C w) {d : 𝟙_ C ⟶ A}
    (e : d ▷ A ≫ m ≫ l = (λ_ A).hom ≫ w) (X : C) :
    (λ_ X).inv ≫ d ▷ X ≫ (b X).hom = (ρ_ X).inv ≫ X ◁ d := by
  apply form_ext hh
  have j' : (b X).inv ≫ w ▷ X ≫ (λ_ X).hom = X ◁ w ≫ (ρ_ X).hom := by
    apply (cancel_epi (b X).hom).mp
    rw [Iso.hom_inv_id_assoc,← assoc,show (b X).hom ≫ X ◁ w = _ from hw X,assoc,assoc,
      Iso.inv_hom_id,comp_id]
  calc
    _ = (b X).inv ≫ (λ_ (A ⊗ X)).inv ≫ (α_ _ _ _).inv ≫
        (d ▷ A ≫ m ≫ l) ▷ X ≫ (λ_ _).hom := by
      rw [comp_whiskerRight,comp_whiskerRight,assoc,assoc,slide_form k C hl,
        associator_naturality_left_assoc,← whisker_exchange_assoc]
      monoidal
    _ = X ◁ w ≫ (ρ_ X).hom := by rw [e,← j']; monoidal
    _ = _ := by
      rw [comp_whiskerRight,assoc,associator_naturality_middle_assoc,
        ← whiskerLeft_comp_assoc,e]
      monoidal

theorem invariant_line (hl : Invariant k C l) (hh : PerfectEvaluation (m ≫ l))
    (hw : Invariant k C w) : ∃ x : k, w = x • l := by
  obtain ⟨d,e⟩ := represent_form hh w
  obtain ⟨x,hx⟩ := (IsTensorCategory.unit_scalars (k := k) (C := C)).surjective (End.of (d ≫ j))
  have z : d ≫ j = x • 𝟙 _ := (congrArg End.asHom hx).symm
  have u : d = x • i := by
    apply act_ext k C
    intro X
    have h := congrArg (· ≫ X ◁ j) (central_element hl hh hw e X)
    simp only [assoc,slide_aug,← whiskerLeft_comp,z,MonoidalLinear.whiskerLeft_smul,
      whiskerLeft_id,Linear.comp_smul,comp_id] at h
    apply (cancel_epi (λ_ X).inv).mp
    apply (cancel_mono (ρ_ X).inv).mp
    rw [assoc,assoc,assoc,h,MonoidalLinear.smul_whiskerRight,Linear.smul_comp,
      unit_act,Linear.smul_comp,Linear.comp_smul,Iso.inv_hom_id_assoc]
  refine ⟨x,?_⟩
  rw [u,MonoidalLinear.smul_whiskerRight,Linear.smul_comp,← assoc (i ▷ A),unit_mul,
    ← Linear.comp_smul,cancel_epi] at e
  exact e.symm

end CatLib.AdjointEnd
