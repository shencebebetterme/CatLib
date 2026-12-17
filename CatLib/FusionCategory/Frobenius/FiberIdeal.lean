/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 22:42:23 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FiniteInvariant
public import CatLib.TensorCategory.Condensation.LocalModules

/-! # The ideal of a quotient algebra and its square

For an algebra map q : A → E the kernel J is a right ideal. Its square
is stable under the right action. Consequently multiplication descends
to an action of E on J/J².
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.FiberIdeal
open CategoryTheory MonoidalCategory BraidedCategory MonObj Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k : Type*} [Field k] {C : Type*} [Category* C] [FusionCategory k C]
    {A E : C} [MonObj A] [MonObj E] (q : A ⟶ E) [IsMonHom q]
local notation "J" => kernel q
local notation "j" => kernel.ι q

def act : J ⊗ A ⟶ J :=
  kernel.lift q (j ▷ A ≫ μ[A]) (by
    rw [Category.assoc, IsMonHom.mul_hom, whiskerRight_comp_tensorHom_assoc, kernel.condition]
    simp)

@[reassoc] theorem act_in : act q ≫ j = j ▷ A ≫ μ[A] := kernel.lift_ι _ _ _

theorem act_unit : J ◁ η[A] ≫ act q = (ρ_ J).hom := by
  apply (cancel_mono j).mp
  rw [Category.assoc, act_in, whisker_exchange_assoc, MonObj.mul_one, rightUnitor_naturality]

theorem act_assoc : act q ▷ A ≫ act q = (α_ J A A).hom ≫ J ◁ μ[A] ≫ act q := by
  have h := ((j ▷ A) ▷ A) ≫= MonObj.mul_assoc A
  rw [← Category.assoc, ← comp_whiskerRight, ← act_in, comp_whiskerRight, Category.assoc,
    ← act_in, associator_naturality_left_assoc, ← whisker_exchange_assoc, ← act_in] at h
  apply (cancel_mono j).mp
  rw [Category.assoc, Category.assoc, Category.assoc, h]

/-- Multiplication on the nonunital ideal. -/
def product : J ⊗ J ⟶ J := J ◁ j ≫ act q

@[reassoc] theorem product_in : product q ≫ j = (j ⊗ₘ j) ≫ μ[A] := by
  rw [product, Category.assoc, act_in, tensorHom_def', Category.assoc]

theorem product_act : product q ▷ A ≫ act q =
    (α_ J J A).hom ≫ J ◁ act q ≫ product q := by
  rw [product, comp_whiskerRight, Category.assoc, act_assoc, associator_naturality_middle_assoc,
    ← whiskerLeft_comp_assoc, ← act_in, whiskerLeft_comp, Category.assoc]

theorem product_assoc : product q ▷ J ≫ product q =
    (α_ J J J).hom ≫ J ◁ product q ≫ product q := by
  conv_lhs => rhs; rw [product]
  rw [← whisker_exchange_assoc, product_act, associator_naturality_right_assoc,
    ← whiskerLeft_comp_assoc]
  rfl

theorem product_comm [BraidedCategory C] [IsCommMonObj A] :
    (β_ J J).hom ≫ product q = product q := by
  apply (cancel_mono j).mp
  rw [Category.assoc, product_in, ← braiding_naturality_assoc, IsCommMonObj.mul_comm]

abbrev conormal : C := cokernel (product (k := k) q)

def proj : J ⟶ conormal (k := k) q := cokernel.π (product q)

instance : Epi (proj (k := k) q) := inferInstanceAs (Epi (cokernel.π (product q)))

@[reassoc (attr := simp)] theorem product_proj : product q ≫ proj (k := k) q = 0 :=
  cokernel.condition (product q)

theorem square_stable : product q ▷ A ≫ act q ≫ proj (k := k) q = 0 := by
  rw [← Category.assoc, product_act]
  simp

/-- Killing the square permits descent in the first argument. -/
theorem descend_left (s : conormal (k := k) q ⟶ J)
    (hs : s ≫ proj (k := k) q = 𝟙 _) :
    (proj (k := k) q ≫ s) ▷ A ≫ act q ≫ proj (k := k) q =
      act q ≫ proj (k := k) q := by
  let adj := tensorRightAdjunction A (Aᘁ)
  let f := adj.homEquiv J (conormal (k := k) q) (act q ≫ proj (k := k) q)
  have hf : product q ≫ f = 0 := by
    dsimp only [f]
    rw [← adj.homEquiv_naturality_left]
    change adj.homEquiv _ _ (product q ▷ A ≫ _) = _
    rw [square_stable, Adjunction.homAddEquiv_zero]
  have hd : proj (k := k) q ≫ cokernel.desc _ f hf = f := cokernel.π_desc ..
  apply (adj.homEquiv _ _).injective
  change adj.homEquiv _ _ ((tensorRight A).map (_ ≫ s) ≫ _) = f
  rw [Adjunction.homEquiv_naturality_left]
  change (proj (k := k) q ≫ s) ≫ f = f
  rw [← hd, Category.assoc, ← Category.assoc s, hs, Category.id_comp]

/-- The ideal itself acts trivially after taking the quotient by its square. -/
theorem descend_right (i : E ⟶ A) (hi : i ≫ q = 𝟙 _) :
    J ◁ (q ≫ i) ≫ act q ≫ proj (k := k) q = act q ≫ proj (k := k) q := by
  let u := kernel.lift q (𝟙 A - q ≫ i) (by rw [Preadditive.sub_comp, Category.id_comp,
    Category.assoc, hi, Category.comp_id, sub_self])
  have he : u ≫ j = 𝟙 A - q ≫ i := kernel.lift_ι _ _ _
  have hz : J ◁ (u ≫ j) ≫ act q ≫ proj (k := k) q = 0 := by
    rw [whiskerLeft_comp, Category.assoc, ← Category.assoc (J ◁ j), ← product, product_proj,
      comp_zero]
  have hsub : J ◁ (𝟙 A - q ≫ i) = J ◁ 𝟙 A - J ◁ (q ≫ i) := (tensorLeft J).map_sub
  rw [he, hsub, whiskerLeft_id, Preadditive.sub_comp,
    Category.id_comp] at hz
  exact (sub_eq_zero.mp hz).symm

end CatLib.Frobenius.FiberIdeal
