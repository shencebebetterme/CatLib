/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 18:30:31 +08:00
-/
module

public import CatLib.TensorCategory.Laws

/-!
# Tensor products of quotients

For the tensor product filtration in EGNO 4.12.6, maps killing the previous
step in each of two filtrations descend to the tensor of the successive quotients.
-/

@[expose] public section
namespace CatLib
open CategoryTheory Limits MonoidalCategory

variable {C : Type*} [Category* C] [Abelian C] [MonoidalCategory C] [RigidCategory C]
    [MonoidalPreadditive C] {A X U B Y V Z : C}
    {i : A ⟶ X} {p : X ⟶ U} {j : B ⟶ Y} {q : Y ⟶ V}
    {w : i ≫ p = 0} {w' : j ≫ q = 0}
    (s : (ShortComplex.mk i p w).ShortExact) (t : (ShortComplex.mk j q w').ShortExact)
include s t

/-- The tensor of two quotient maps is an epimorphism. -/
theorem tensor_quotient_epi : Epi (p ⊗ₘ q) := by
  have : Epi (p ▷ Y) := (tensorRight_shortExact Y s).epi_g
  have : Epi (U ◁ q) := (tensorLeft_shortExact U t).epi_g
  rw [tensorHom_def]
  infer_instance

/-- A map on `X ⊗ Y` killing `A ⊗ Y` and `X ⊗ B` factors through
`(X/A) ⊗ (Y/B)`. Descend in the first variable, then use interchange
and the epimorphism `p ▷ B` to descend in the second variable. -/
theorem tensor_quotient_desc (f : X ⊗ Y ⟶ Z) (hi : i ▷ Y ≫ f = 0) (hj : X ◁ j ≫ f = 0) :
    ∃ g : U ⊗ V ⟶ Z, (p ⊗ₘ q) ≫ g = f := by
  obtain ⟨a, ha⟩ := CokernelCofork.IsColimit.desc' (tensorRight_shortExact Y s).gIsCokernel f hi
  change U ⊗ Y ⟶ Z at a
  change p ▷ Y ≫ a = f at ha
  have kill : U ◁ j ≫ a = 0 := by
    have : Epi (p ▷ B) := (tensorRight_shortExact B s).epi_g
    apply (cancel_epi (p ▷ B)).mp
    rw [← whisker_exchange_assoc, ha, hj, comp_zero]
  obtain ⟨g, hg⟩ := CokernelCofork.IsColimit.desc' (tensorLeft_shortExact U t).gIsCokernel a kill
  change U ◁ q ≫ g = a at hg
  exact ⟨g, by rw [tensorHom_def, Category.assoc, hg, ha]⟩

/-- The induced map of quotient tensors is uniquely determined by its composite
with the tensor of the quotient maps. -/
theorem tensor_quotient_desc_unique (f : X ⊗ Y ⟶ Z) (hi : i ▷ Y ≫ f = 0)
    (hj : X ◁ j ≫ f = 0) : ∃! g : U ⊗ V ⟶ Z, (p ⊗ₘ q) ≫ g = f := by
  obtain ⟨g, hg⟩ := tensor_quotient_desc s t f hi hj
  have := tensor_quotient_epi s t
  exact ⟨g, hg, fun _ h => (cancel_epi (p ⊗ₘ q)).mp (h.trans hg.symm)⟩

end CatLib
