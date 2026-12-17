/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:23:47 +08:00
-/
module

public import CatLib.TensorCategory.Deequivariantization.Recovery
public import CatLib.TensorCategory.Deequivariantization.Translation

/-! # Coordinates of the regular function algebra

Under `U Ind 𝟙 = ⨁ g, T g 𝟙 ≅ ⨁ g, 𝟙`, the internal End algebra of the
unit has pointwise multiplication and constant unit. The action permutes
the delta functions by left translation. Neither a basis in a vector
space nor a choice of strictification is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits CategoricalGroupAction MonObj
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts forgetAction

variable {G : Type*} [Group G] [Finite G] (C : Type*) [Category* C] [CategoricalGroupAction G C]
  [Abelian C] [MonoidalCategory C] [MonoidalGroupAction G C]

local notation "A" => regularAlgebra G C
local notation "𝟭ₑ" => (𝟙_ (EquivariantObject G C))
local notation "H" => TensorFunctor.unitInternalHom (coinductionAdjunction G C)

/-- The delta function at `g`, obtained by translating the identity summand. -/
def regularDelta (g : G) : 𝟙_ C ⟶ (A).X.obj :=
  translate g (𝟭ₑ) (A).X (inductionι G (𝟙_ C))

/-- Evaluation at `g`, obtained by translating the identity-coordinate counit. -/
def regularEval (g : G) : (A).X.obj ⟶ 𝟙_ C :=
  translate g (A).X (𝟭ₑ) (inductionπ G (𝟙_ C))

theorem regularDelta_eq (g : G) :
    regularDelta C g = Functor.LaxMonoidal.ε (act C g) ≫ biproduct.ι (orbit G (𝟙_ C)) g := by
  change _ ≫ (act C g).map (inductionι G (𝟙_ C)) ≫ (inductionAction _ g).hom = _
  rw [map_inductionι]
  rfl

theorem regularEval_eq (g : G) :
    regularEval C g = biproduct.π (orbit G (𝟙_ C)) g ≫ Functor.OplaxMonoidal.η (act C g) := by
  change (inductionAction _ g).inv ≫ (act C g).map (inductionπ G (𝟙_ C)) ≫ _ = _
  rw [← Category.assoc, map_inductionπ]
  rfl

@[reassoc (attr := simp)] theorem regularDelta_eval (g : G) :
    regularDelta C g ≫ regularEval C g = 𝟙 (𝟙_ C) := by
  rw [regularDelta_eq, regularEval_eq, Category.assoc, biproduct.ι_π_self_assoc,
    Functor.Monoidal.ε_η]

@[reassoc] theorem regularDelta_eval_ne {g h : G} (ne : g ≠ h) :
    regularDelta C g ≫ regularEval C h = 0 := by
  rw [regularDelta_eq, regularEval_eq, Category.assoc, biproduct.ι_π_ne_assoc _ ne,
    zero_comp, comp_zero]

theorem translate_regularDelta (g h : G) :
    translate g (𝟭ₑ) (A).X (regularDelta C h) = regularDelta C (g*h) :=
  (translate_mul g h _ _ _).symm

theorem translate_regularEval (g h : G) :
    translate g (A).X (𝟭ₑ) (regularEval C h) = regularEval C (g*h) :=
  (translate_mul g h _ _ _).symm

/-- Evaluation at the identity sends the internal identity to `1`. -/
theorem regular_one_counit :
    η[(A).X].hom ≫ inductionπ G (𝟙_ C) = 𝟙 (𝟙_ C) := by
  apply (cancel_epi (ρ_ (𝟙_ C)).hom).mp
  have t := ModuleInternalHom.identity_eval ((H) (𝟙_ C))
  rw [TensorFunctor.unitInternalHom_eval, coinduction_counit] at t
  change (ModuleInternalHom.identity ((H) (𝟙_ C))).hom ▷ (𝟙_ C) ≫
    (ρ_ _).hom ≫ inductionπ G _ = _ at t
  erw [rightUnitor_naturality_assoc] at t
  refine t.trans ?_
  change (𝟙 _ ▷ (𝟙_ C) ≫ (λ_ (𝟙_ C)).hom) = _
  monoidal

/-- At the identity, multiplication is the tensor product of the two counits. -/
theorem regular_mul_counit :
    μ[(A).X].hom ≫ inductionπ G (𝟙_ C) =
      (inductionπ G (𝟙_ C) ⊗ₘ inductionπ G (𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom := by
  let h := (H) (𝟙_ C)
  let e := inductionπ G (𝟙_ C)
  apply (cancel_epi (ρ_ ((A).X.obj ⊗ (A).X.obj)).hom).mp
  have t := ModuleInternalHom.composition_eval h h h
  rw [TensorFunctor.unitInternalHom_eval, coinduction_counit] at t
  change (ModuleInternalHom.composition h h h).hom ▷ (𝟙_ C) ≫ (ρ_ (A).X.obj).hom ≫ e =
    _ ≫ (A).X.obj ◁ ((ρ_ (A).X.obj).hom ≫ e) ≫ (ρ_ (A).X.obj).hom ≫ e at t
  erw [rightUnitor_naturality_assoc] at t
  refine t.trans ?_
  change (𝟙 ((A).X.obj ⊗ (A).X.obj) ▷ (𝟙_ C) ≫ (α_ (A).X.obj (A).X.obj (𝟙_ C)).hom) ≫
      (A).X.obj ◁ ((ρ_ (A).X.obj).hom ≫ e) ≫ (ρ_ (A).X.obj).hom ≫ e =
    (ρ_ _).hom ≫ (e ⊗ₘ e) ≫ (λ_ _).hom
  simp only [id_whiskerRight, Category.id_comp, whiskerLeft_comp, tensorHom_def', Category.assoc]
  monoidal

/-- The unit is the constant function `g ↦ 1`. -/
@[reassoc] theorem regular_one_eval (g : G) : η[(A).X].hom ≫ regularEval C g = 𝟙 (𝟙_ C) := by
  have e := congrArg (translate g (𝟭ₑ) (𝟭ₑ)) (regular_one_counit (G := G) C)
  rw [translate_comp g (𝟭ₑ) (A).X, translate_hom] at e
  exact e.trans (translate_id g (𝟭ₑ))

/-- Multiplication is pointwise, `ev_g(fh) = ev_g(f) ev_g(h)`. -/
@[reassoc] theorem regular_mul_eval (g : G) :
    μ[(A).X].hom ≫ regularEval C g =
      (regularEval C g ⊗ₘ regularEval C g) ≫ (λ_ (𝟙_ C)).hom := by
  have e := congrArg (translate g ((A).X ⊗ (A).X) (𝟭ₑ)) (regular_mul_counit (G := G) C)
  rw [translate_comp g _ (A).X, translate_hom,
    translate_comp g _ ((𝟭ₑ) ⊗ (𝟭ₑ)), translate_tensor g (A).X (𝟭ₑ) (A).X (𝟭ₑ)] at e
  exact e.trans (congrArg (_ ≫ ·) (translate_hom g (λ_ (𝟭ₑ)).hom))

end CatLib.EquivariantObject
