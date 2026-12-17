/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 22:44:55 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FiberIdeal

/-! # The local module J/J² attached to a quotient algebra

The conormal object has a canonical right action of the quotient algebra.
Trivial twist of the original algebra forces this module to be local.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.FiberIdeal
open CategoryTheory MonoidalCategory BraidedCategory MonObj Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {C : Type*} [Category* C] [FusionCategory ℂ C]
    {A E : C} [MonObj A] [MonObj E] (q : A ⟶ E) [IsMonHom q] [Epi q]
local notation "J" => kernel q
local notation "j" => kernel.ι q
local notation "L" => conormal (k := ℂ) q
local notation "p" => proj (k := ℂ) q

private theorem split {X Y : C} (f : X ⟶ Y) [Epi f] : IsSplitEpi f :=
  let := FusionCategory.projective ℂ Y
  ⟨⟨⟨Projective.factorThru (𝟙 Y) f, Projective.factorThru_comp _ _⟩⟩⟩

/-- Descend through the two arguments, using the relation on each
kernel separately. The defining identity characterizes the result. -/
theorem exists_action : ∃ m : L ⊗ E ⟶ L, (p ⊗ₘ q) ≫ m = act q ≫ p := by
  let := split q
  let := split p
  refine ⟨(section_ p ⊗ₘ section_ q) ≫ act q ≫ p, ?_⟩
  rw [← Category.assoc, tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_def, Category.assoc,
    descend_right q (section_ q) (IsSplitEpi.id q), descend_left q (section_ p) (IsSplitEpi.id p)]

def action : L ⊗ E ⟶ L := (exists_action q).choose

@[reassoc] theorem proj_action : (p ⊗ₘ q) ≫ action q = act q ≫ p :=
  (exists_action q).choose_spec

theorem action_unit : L ◁ η[E] ≫ action q = (ρ_ L).hom := by
  let := split p
  have : Epi (p ▷ 𝟙_ C) := (tensorRight _).map_epi p
  apply (cancel_epi (p ▷ 𝟙_ C)).mp
  rw [← IsMonHom.one_hom q, whiskerLeft_comp, Category.assoc, ← whisker_exchange_assoc,
    ← MonoidalCategory.tensorHom_def_assoc, proj_action, ← Category.assoc, act_unit,
    rightUnitor_naturality]

theorem action_assoc : action q ▷ E ≫ action q =
    (α_ L E E).hom ≫ L ◁ μ[E] ≫ action q := by
  let := split q
  let := split p
  have h : Epi ((p ⊗ₘ q) ⊗ₘ q) := by
    apply epi_of_epi_fac (f := (section_ p ⊗ₘ section_ q) ⊗ₘ section_ q) (h := 𝟙 _)
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, IsSplitEpi.id, IsSplitEpi.id,
      id_tensorHom_id, id_tensorHom_id]
  apply (cancel_epi ((p ⊗ₘ q) ⊗ₘ q)).mp
  rw [tensorHom_comp_whiskerRight_assoc, proj_action, associator_naturality_assoc,
    tensorHom_comp_whiskerLeft_assoc, ← IsMonHom.mul_hom,
    ← whiskerRight_comp_tensorHom_assoc, ← whiskerLeft_comp_tensorHom_assoc, proj_action,
    ← Category.assoc, act_assoc]
  simp only [Category.assoc]

def moduleObj : RightModules E :=
  RightModules.ofAction (X := L) ⟨action q, action_unit q,
    by rw [action_assoc, Iso.inv_hom_id_assoc]⟩

variable [BraidedCategory C] (t : BraidingTwist C) (ht : t.θ.hom.app A = 𝟙 A)
include ht

theorem local_module : IsLocalModule E (moduleObj q) := by
  have he : t.θ.hom.app E = 𝟙 E := by
    apply (cancel_epi q).mp
    exact (t.θ.hom.naturality q).trans (by rw [ht]; simp)
  have hj : t.θ.hom.app J = 𝟙 J := by
    apply (cancel_mono j).mp
    exact (t.θ.hom.naturality j).symm.trans (by rw [ht]; simp)
  have hl : t.θ.hom.app (moduleObj q).A = 𝟙 _ := by
    change t.θ.hom.app L = 𝟙 L
    apply (cancel_epi p).mp
    exact (t.θ.hom.naturality p).trans (by rw [hj]; simp)
  rw [isLocalModule_iff_twist_linear t he, hl, id_whiskerRight, Category.id_comp]
  exact (Category.comp_id _).symm

end CatLib.Frobenius.FiberIdeal
