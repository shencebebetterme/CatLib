/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 16:23:53 +08:00
-/
module

public import CatLib.FusionCategory.Integrals.Contraction

/-! # The categorical Sweedler powers -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.Integrals
open CategoryTheory MonoidalCategory Limits Category
set_option backward.isDefEq.respectTransparency false

section
variable {C : Type*} [Category* C] [MonoidalCategory C] {W V U X Y : C}

/-- Prepend n copies of Y to a variable tail V. -/
def word (Y : C) : ℕ → C → C
  | 0, V => V
  | n+1, V => word Y n (Y ⊗ V)

def tailMap (Y : C) : ∀ n, {V W : C} → (V ⟶ W) → (word Y n V ⟶ word Y n W)
  | 0, _, _, f => f
  | n+1, _, _, f => tailMap Y n (Y ◁ f)

/-- Propagate the cut one letter at a time, leaving the word order intact. -/
def shift : ∀ n, {W V : C} → (W ⊗ X ⟶ Y ⊗ V) →
    (word Y n W ⊗ X ⟶ Y ⊗ word Y n V)
  | 0, _, _, g => g
  | n+1, _, _, g => shift n ((α_ Y _ _).hom ≫ Y ◁ g)

theorem shift_pre (n : ℕ) (f : U ⟶ W) (g : W ⊗ X ⟶ Y ⊗ V) :
    shift n (f ▷ X ≫ g) = tailMap Y n f ▷ X ≫ shift n g := by
  induction n generalizing U W V with
  | zero => rfl
  | succ n ih =>
    rw [shift,shift,tailMap, ← ih, associator_naturality_middle_assoc, whiskerLeft_comp]

theorem shift_post (n : ℕ) (g : W ⊗ X ⟶ Y ⊗ V) (f : V ⟶ U) :
    shift n (g ≫ Y ◁ f) = shift n g ≫ Y ◁ tailMap Y n f := by
  induction n generalizing U W V with
  | zero => rfl
  | succ n ih =>
    rw [shift,shift,tailMap, ← ih, assoc, whiskerLeft_comp]

theorem shift_input (n : ℕ) (f : U ⟶ X) (g : W ⊗ X ⟶ Y ⊗ V) :
    word Y n W ◁ f ≫ shift n g = shift n (W ◁ f ≫ g) := by
  induction n generalizing W V with
  | zero => rfl
  | succ n ih =>
    rw [shift,shift]
    erw [ih ((α_ Y W X).hom ≫ Y ◁ g),associator_naturality_right_assoc,whiskerLeft_comp]

end

variable (k : Type*) [Field k] {C : Type*} [Category* C] [FiniteTensorCategory k C]
  {I : C ⥤ Center C} (a : Center.forget C ⊣ I)
local notation "A" => Sigma.fst (I.obj (𝟙_ C))
local notation "m" => Center.Hom.f (MonObj.mul (X := Mon.X (TensorFunctor.inducedUnitAlgebra a)))
local notation "u₀" => Center.Hom.f (MonObj.one (X := Mon.X (TensorFunctor.inducedUnitAlgebra a)))
local notation "ε₀" => NatTrans.app (Adjunction.counit a) (𝟙_ C)
variable [IsAlgClosed k] {D : C} (d : IsTensorInvertible D)
  {t : 𝟙_ C ⟶ (I.obj D).1} (h : LeftInvariant (leftAction a D) (a.counit.app (𝟙_ C)) t)

theorem shift_contract (n : ℕ) {X Y V : C} (f : X ⟶ Y) (b : V ⊗ X ⟶ X ⊗ V) :
    contract k a d h (shift n (b ≫ f ▷ V)) =
      contract k a d h (shift n b) ≫ f ▷ D := by
  induction n generalizing V with
  | zero => exact (contract_output k a d h f b).symm
  | succ n ih =>
    let g := (α_ Y V X).hom ≫ Y ◁ b
    let c := (α_ X V X).hom ≫ X ◁ b
    have e : (f ▷ V) ▷ X ≫ g = c ≫ f ▷ (X ⊗ V) := by
      unfold g c
      rw [associator_naturality_left_assoc, ← whisker_exchange, assoc]
    rw [shift, whiskerLeft_comp, ← assoc, shift_post, ← contract_move, ← shift_pre, e]
    exact ih c

/-- The n+1 strand composite (6.3)–(6.7), using the dual of the
whole n-fold tensor product as the closing block. -/
def sweedlerTransform (n : ℕ) : 𝟭 C ⟶ tensorRight D where
  app X := contract k a d h (shift n ((λ_ X).hom ≫ (ρ_ X).inv))
  naturality X Y f := by
    change f ≫ contract k a d h (shift n ((λ_ Y).hom ≫ (ρ_ Y).inv)) =
      contract k a d h (shift n ((λ_ X).hom ≫ (ρ_ X).inv)) ≫ f ▷ D
    rw [contract_input, shift_input, ← assoc, leftUnitor_naturality,
      assoc, rightUnitor_inv_naturality, ← assoc, shift_contract]

/-- Definition 6.1, indexed by the number of closed strands. -/
def sweedlerPower (n : ℕ) : 𝟙_ C ⟶ (I.obj D).1 :=
  (transformEquiv k a D).symm (sweedlerTransform k a d h n)

theorem sweedlerPower_spec (n : ℕ) :
    transform k a (sweedlerPower k a d h n) = sweedlerTransform k a d h n := by
  rw [← transformEquiv_apply,sweedlerPower,LinearEquiv.apply_symm_apply]

end CatLib.FusionCenter.Integrals
