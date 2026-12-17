/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 01:58:49 +08:00
-/
module

public import CatLib.TensorCategory.Module.HochschildMultiplication
public import CatLib.TensorCategory.Module.PrecompositionExact
public import CatLib.CategoryTheory.Monoidal.Duality.DualUniqueness
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Comparing a chosen enveloping action with the regular action

A pure pair (X,Y) in the enveloping tensor category acts on a third object
by (X ⊗ M) ⊗ Y. These data record the functorial identification and its two
usual module coherence diagrams. They include the action on morphisms
between arbitrary objects, which is needed to compare multiplication.
-/

@[expose] public section
noncomputable section
namespace CatLib.InternalHochschild

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Functor.Monoidal
open scoped CategoryTheory.Prod MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

variable {C E : Type*} [Category* C] [MonoidalCategory C] [Category* E] [MonoidalCategory E]

/-- The regular action of a pure pair, expressed in C. -/
abbrev sandwich (P : C × Cᴹᵒᵖ) (M : C) := (P.1 ⊗ M) ⊗ unmop P.2

/-- The associator of the regular enveloping action. -/
def sandwichAssoc (P Q : C × Cᴹᵒᵖ) (M : C) :
    sandwich (P ⊗ Q) M ≅ sandwich P (sandwich Q M) :=
  (α_ _ _ _).symm ≪≫
    whiskerRightIso (whiskerRightIso (α_ P.1 Q.1 M) (unmop Q.2)) (unmop P.2) ≪≫
    whiskerRightIso (α_ P.1 (Q.1 ⊗ M) (unmop Q.2)) (unmop P.2)

variable (J : C × Cᴹᵒᵖ ⥤ E) [J.Monoidal] [MonoidalLeftAction E C]

/-- A coherent realization of the defining regular enveloping action. -/
structure RegularEnvelopingAction where
  iso (P : C × Cᴹᵒᵖ) (M : C) : J.obj P ⊙ₗ M ≅ sandwich P M
  natural {P Q : C × Cᴹᵒᵖ} {M N : C} (f : P ⟶ Q) (g : M ⟶ N) :
    (J.map f ⊙ₗₘ g) ≫ (iso Q N).hom = (iso P M).hom ≫ ((f.1 ⊗ₘ g) ⊗ₘ f.2.unmop)
  assoc (P Q : C × Cᴹᵒᵖ) (M : C) :
    (αₗ (J.obj P) (J.obj Q) M).hom ≫ J.obj P ⊴ₗ (iso Q M).hom ≫ (iso P (sandwich Q M)).hom =
      (μIso J P Q).hom ⊵ₗ M ≫ (iso (P ⊗ Q) M).hom ≫ (sandwichAssoc P Q M).hom
  unit (M : C) : (εIso J).hom ⊵ₗ M ≫ (iso (𝟙_ (C × Cᴹᵒᵖ)) M).hom =
    (λₗ[E] M).hom ≫ (λ_ M).inv ≫ (ρ_ ((𝟙_ C) ⊗ M)).inv

namespace RegularEnvelopingAction
variable {J} (r : RegularEnvelopingAction J)

/-- Evaluating at the tensor unit recovers the exterior pairing. -/
def orbit : J ⋙ actionRight E (𝟙_ C) ≅ (𝟭 C).prod (unmopEquiv C).functor ⋙ tensor C :=
  NatIso.ofComponents (fun P => r.iso P (𝟙_ C) ≪≫ whiskerRightIso (ρ_ P.1) (unmop P.2)) (by
    intro P Q f
    change J.map f ⊵ₗ (𝟙_ C) ≫ (r.iso Q _).hom ≫ _ = ((r.iso P _).hom ≫ _) ≫ _
    have eq := r.natural f (𝟙 (𝟙_ C))
    rw [actionHom_id] at eq
    rw [← Category.assoc,eq,Category.assoc,Category.assoc]
    congr 1
    change ((f.1 ⊗ₘ 𝟙 (𝟙_ C)) ⊗ₘ f.2.unmop) ≫ (ρ_ Q.1).hom ▷ Q.2.unmop =
      (ρ_ P.1).hom ▷ P.2.unmop ≫ (f.1 ⊗ₘ f.2.unmop)
    monoidal)

theorem natural_obj (P : C × Cᴹᵒᵖ) {M N : C} (g : M ⟶ N) :
    J.obj P ⊴ₗ g ≫ (r.iso P N).hom = (r.iso P M).hom ≫ (P.1 ◁ g) ▷ unmop P.2 := by
  have eq := r.natural (𝟙 P) g
  rw [J.map_id,id_actionHom] at eq
  change _ = (r.iso P M).hom ≫ ((𝟙 P.1 ⊗ₘ g) ⊗ₘ 𝟙 P.2.unmop) at eq
  simpa only [id_tensorHom,tensorHom_id] using eq

end RegularEnvelopingAction
end CatLib.InternalHochschild
