/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 15:55:53 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Duality.MapPairing
public import Mathlib.CategoryTheory.Yoneda

/-! # Recognizing evaluation maps by their universal property -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] {X Y : C}

/-- A perfect evaluation is one that represents maps out of a right tensor product. -/
def PerfectEvaluation (e : Y ⊗ X ⟶ 𝟙_ C) : Prop :=
  ∀ T : C, Function.Bijective (fun f : T ⟶ Y => f ▷ X ≫ e)

theorem perfectEvaluation (p : ExactPairing X Y) : PerfectEvaluation p.evaluation' := by
  let := p
  intro T
  let i := (λ_ Y).symm.homToEquiv.trans (tensorRightHomEquiv T X Y (𝟙_ C)).symm
  convert i.bijective using 1
  funext f
  change f ▷ X ≫ ε_ X Y = (f ≫ (λ_ Y).inv) ▷ X ≫ (α_ (𝟙_ C) Y X).hom ≫
    (𝟙_ C) ◁ ε_ X Y ≫ (ρ_ (𝟙_ C)).hom
  monoidal

/-- In the presence of any right dual, a perfect evaluation extends to an exact pairing. -/
theorem PerfectEvaluation.pairing [HasRightDual X] {e : Y ⊗ X ⟶ 𝟙_ C}
    (h : PerfectEvaluation e) : ∃ p : ExactPairing X Y, p.evaluation' = e := by
  let b := perfectEvaluation (HasRightDual.exact (X := X))
  obtain ⟨f,hf⟩ := (b Y).surjective e
  have iso : IsIso f := by
    apply isIso_of_yoneda_map_bijective
    intro T
    have eq : (fun g : T ⟶ Y => g ▷ X ≫ e) =
        (fun x : T ⟶ Xᘁ => x ▷ X ≫ ε_ X (Xᘁ)) ∘ (fun g => g ≫ f) := by
      funext g
      rw [← hf, Function.comp_apply, comp_whiskerRight, Category.assoc]
      rfl
    have hh := h T
    rw [eq] at hh
    exact (Function.Bijective.of_comp_iff' (b T) _).mp hh
  exact ⟨exactPairingCongrRight (asIso f), hf⟩

end CatLib
