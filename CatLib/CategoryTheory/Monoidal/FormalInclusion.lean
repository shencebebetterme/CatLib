/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 16:51:30 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.FormalCoproduct

/-! # The fully faithful braided inclusion into formal coproducts -/

@[expose] public section
noncomputable section
namespace CategoryTheory.Limits.FormalCoproduct
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe w
variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- The identity on entries identifies the product of singleton families
with the singleton of the tensor product. -/
def inclTensor (X Y : C) :
    (incl.{w} C).obj X ⊗ (incl.{w} C).obj Y ≅ (incl.{w} C).obj (X ⊗ Y) :=
  isoOfComponents (Equiv.punitProd _) (fun _ => Iso.refl _)

def inclCore (C : Type*) [Category* C] [MonoidalCategory C] :
    (incl.{w} C).CoreMonoidal where
  εIso := Iso.refl _
  μIso := inclTensor
  μIso_hom_natural_left f X := by
    refine hom_ext (by rfl) ?_
    intro i
    rw [eqToHom_refl, Category.comp_id]
    change (f ⊗ₘ 𝟙 X) ≫ 𝟙 _ = 𝟙 _ ≫ f ▷ X
    rw [Category.id_comp, Category.comp_id, tensorHom_id]
  μIso_hom_natural_right X f := by
    refine hom_ext (by rfl) ?_
    intro i
    rw [eqToHom_refl, Category.comp_id]
    change (𝟙 X ⊗ₘ f) ≫ 𝟙 _ = 𝟙 _ ≫ X ◁ f
    rw [Category.id_comp, Category.comp_id, id_tensorHom]
  associativity X Y Z := by
    refine hom_ext (by rfl) ?_
    intro i
    rw [eqToHom_refl, Category.comp_id]
    change (𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _ ≫ (α_ X Y Z).hom = (α_ X Y Z).hom ≫ (𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _
    simp only [id_tensorHom_id, Category.id_comp, Category.comp_id]
  left_unitality X := by
    refine hom_ext (by rfl) ?_
    intro i
    rw [eqToHom_refl, Category.comp_id]
    change (λ_ X).hom = (𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _ ≫ (λ_ X).hom
    simp only [id_tensorHom_id, Category.id_comp]
  right_unitality X := by
    refine hom_ext (by rfl) ?_
    intro i
    rw [eqToHom_refl, Category.comp_id]
    change (ρ_ X).hom = (𝟙 _ ⊗ₘ 𝟙 _) ≫ 𝟙 _ ≫ (ρ_ X).hom
    simp only [id_tensorHom_id, Category.id_comp]

instance inclMonoidal : (incl.{w} C).Monoidal := (inclCore C).toMonoidal

instance inclBraided [BraidedCategory C] : (incl.{w} C).Braided where
  braided X Y := by
    refine hom_ext (by rfl) ?_
    intro i
    rw [eqToHom_refl, Category.comp_id]
    change 𝟙 _ ≫ (β_ X Y).hom = (β_ X Y).hom ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id]

variable {A B D E : FormalCoproduct.{w} C}

/-- An inclusion of a subfamily, allowing isomorphisms on its entries. -/
structure Subfamily (f : A ⟶ B) : Prop where
  inj : Function.Injective f.f
  iso (i : A.I) : IsIso (f.φ i)

omit [MonoidalCategory C] in
theorem Subfamily.mono {f : A ⟶ B} (h : Subfamily f) : Mono f := by
  constructor
  rintro D ⟨g, u⟩ ⟨k, v⟩ e
  obtain ⟨e₁, e₂⟩ := (hom_ext_iff _ _).mp e
  have eq : g = k := funext fun i => h.inj (congrFun e₁ i)
  subst k
  refine hom_ext (by rfl) ?_
  intro i
  rw [eqToHom_refl, Category.comp_id]
  have := h.iso (g i)
  apply (cancel_mono (f.φ (g i))).mp
  specialize e₂ i
  rw [eqToHom_refl, Category.comp_id] at e₂
  exact e₂

omit [MonoidalCategory C] in
theorem Subfamily.id (A : FormalCoproduct.{w} C) : Subfamily (𝟙 A) :=
  ⟨Function.injective_id, fun i => inferInstanceAs (IsIso (𝟙 (A.obj i)))⟩

theorem Subfamily.tensor {f : A ⟶ B} {g : D ⟶ E} (h : Subfamily f) (k : Subfamily g) :
    Subfamily (f ⊗ₘ g) := by
  refine ⟨?_, ?_⟩
  · intro x y e
    change (f.f x.1, g.f x.2) = (f.f y.1, g.f y.2) at e
    obtain ⟨a, b⟩ := Prod.mk.inj e
    exact Prod.ext (h.inj a) (k.inj b)
  intro i
  have := h.iso i.1
  have := k.iso i.2
  exact inferInstanceAs (IsIso (f.φ i.1 ⊗ₘ g.φ i.2))

omit [MonoidalCategory C] in
theorem subfamily_of_entry (B : FormalCoproduct.{w} C) (i : B.I) :
    Subfamily (Hom.fromIncl (Y := B) i (𝟙 (B.obj i))) :=
  ⟨fun _ _ _ => rfl, fun _ => inferInstanceAs (IsIso (𝟙 (B.obj i)))⟩

end CategoryTheory.Limits.FormalCoproduct
