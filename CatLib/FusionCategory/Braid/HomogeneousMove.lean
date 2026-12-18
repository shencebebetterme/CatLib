/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 22:06:20 +08:00
-/
module

public import CatLib.FusionCategory.Braid.Blocks

/-! # Checking the movement of projectors on simple objects -/

@[expose] public section
noncomputable section
namespace CatLib.DiagonalBraid
open CategoryTheory MonoidalCategory DeligneTensorProduct
open scoped Classical TensorProduct CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false

open FusionCenter FusionGrading
attribute [local instance] neutralFusionCategory Abelian.hasFiniteBiproducts
universe u
variable {k G A : Type u} [Field k] [IsAlgClosed k] [Group G]
    [CommGroup A] {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]
    [Fintype (SimpleClass C)] {γ : FusionGrading k C G}

omit [Fintype (SimpleClass C)] [IsAlgClosed k] in
theorem move_iso {U V : C} (Z : Center C) (p q : Z.1 ⟶ Z.1) (e : U ≅ V)
    (move : p ▷ V ≫ (Z.2.β V).hom = (Z.2.β V).hom ≫ V ◁ q) :
    p ▷ U ≫ (Z.2.β U).hom = (Z.2.β U).hom ≫ U ◁ q := by
  apply (cancel_epi (Z.1 ◁ e.inv)).mp
  rw [whisker_exchange_assoc,Z.2.naturality,← Category.assoc,move,
    Category.assoc,whisker_exchange,← Category.assoc,← Category.assoc,
    Z.2.naturality,Category.assoc]

theorem move_of_simples (Z : Center C) (p q : Z.1 ⟶ Z.1) {g : G} {X : C}
    (hx : γ.component k C g X)
    (move : ∀ l, γ.degree l = g →
      p ▷ l.rep ≫ (Z.2.β l.rep).hom = (Z.2.β l.rep).hom ≫ l.rep ◁ q) :
    p ▷ X ≫ (Z.2.β X).hom = (Z.2.β X).hom ≫ X ◁ q := by
  apply Semisimple.map_ext_simple (tensorLeft Z.1)
    (IsMultifusionCategory.semisimple (k := k) X)
  intro l f
  by_cases h : f = 0
  · simp [h]
  have m := move l (hx l ⟨f,h⟩)
  change Z.1 ◁ f ≫ _ = Z.1 ◁ f ≫ _
  rw [whisker_exchange_assoc,Z.2.naturality,← Category.assoc,m,
    Category.assoc,whisker_exchange,← Category.assoc,← Category.assoc,
    Z.2.naturality,Category.assoc]

end CatLib.DiagonalBraid
