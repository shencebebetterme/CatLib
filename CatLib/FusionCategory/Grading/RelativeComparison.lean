/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 17:22:24 +08:00
-/
module

public import CatLib.FusionCategory.Grading.RelativeTensorators
public import CatLib.CategoryTheory.Semisimple.SimpleComponentIso
public import CatLib.TensorCategory.Equivariantization.Abelian

/-! # Restriction as a fully faithful functor to the equivariantization

The central morphisms are exactly the relative central morphisms
fixed by all transported coefficients. This realizes the explicit
inverse functor in Gelaki–Naidu–Nikshych, Theorem 3.5.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory Limits
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {k G C : Type*} [Field k] [IsAlgClosed k] [Group G] [Category* C]
    [FusionCategory k C] [Fintype (SimpleClass C)] {γ : FusionGrading k C G}
    {hf : γ.IsFaithful} [Fact γ.NeutralNonzero] [CategoricalGroupAction G (RelativeCenter (γ.component k C 1).ι)]
local notation "P" => γ.component k C 1
local notation "R" => RelativeCenter (ObjectProperty.ι (γ.component k C 1))
local notation "J" => RelativeCenter.restrict (ObjectProperty.ι (γ.component k C 1))
open CategoricalGroupAction Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
namespace RelativeTranslation
variable (s : RelativeTranslation γ hf)
local notation "T" g:max => act R g
local notation "E" => EquivariantObject G R

/-- Restrict the half-braiding and retain the equivariance coming
from the other components. -/
def comparison : Center C ⥤ E where
  obj Z := ⟨(J).obj Z, fun g => s.u g Z, fun g h => (s.mul g h Z).symm⟩
  map f := ⟨(J).map f, fun g => (s.map_u g f).symm⟩

omit [Fact γ.NeutralNonzero] in
theorem fixed {Z W : Center C} (f : s.comparison.obj Z ⟶ s.comparison.obj W) (g : G) :
    γ.translatedCoefficient hf g f.hom = f.hom := by
  apply (cancel_epi (s.u g Z).hom).mp
  exact (s.move g (Z := Z) (W := W) f.hom).symm.trans (f.comm g).symm

omit [Fact γ.NeutralNonzero] in
theorem central {Z W : Center C} (f : s.comparison.obj Z ⟶ s.comparison.obj W) (X : C) :
    f.hom.f ▷ X ≫ (W.2.β X).hom = (Z.2.β X).hom ≫ X ◁ f.hom.f := by
  apply Semisimple.map_ext_simple (tensorLeft Z.1) (IsMultifusionCategory.semisimple (k := k) X)
  intro i a
  change Z.1 ◁ a ≫ _ = Z.1 ◁ a ≫ _
  have h := γ.translatedCoefficient_comm hf (Z := Z) (W := W) f.hom ((γ.component_simple_rep _ i).mpr rfl)
  rw [s.fixed] at h
  erw [whisker_exchange_assoc, W.2.naturality, ← Category.assoc, h, Z.2.naturality_assoc,
    Category.assoc, whisker_exchange]

/-- The preimage simply keeps the underlying map. -/
def fullyFaithful : s.comparison.FullyFaithful where
  preimage f := ⟨f.hom.f,s.central f⟩
  map_preimage _ := rfl
  preimage_map _ := rfl

instance : s.comparison.Faithful := s.fullyFaithful.faithful
instance : s.comparison.Full := s.fullyFaithful.full

/-- Restriction to the neutral component preserves the unit with
the transported equivariance. -/
def comparisonUnit :
    letI := s.tensorAction
    𝟙_ E ≅ s.comparison.obj (𝟙_ (Center C)) := by
  letI := s.tensorAction
  refine EquivariantObject.isoMk (Iso.refl _) ?_
  intro g
  change η (T g) ≫ 𝟙 _ = (T g).map (𝟙 _) ≫ (s.u g (𝟙_ (Center C))).hom
  rw [Category.comp_id, CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

/-- The equivariant tensor comparison is the identity on carriers. -/
def comparisonTensor (Z W : Center C) :
    letI := s.tensorAction
    s.comparison.obj Z ⊗ s.comparison.obj W ≅ s.comparison.obj (Z ⊗ W) := by
  letI := s.tensorAction
  refine EquivariantObject.isoMk (Iso.refl _) ?_
  intro g
  change (δ (T g) ((J).obj Z) ((J).obj W) ≫ ((s.u g Z).hom ⊗ₘ (s.u g W).hom)) ≫ 𝟙 _ =
    (T g).map (𝟙 _) ≫ (s.u g (Z ⊗ W)).hom
  rw [Category.comp_id, CategoryTheory.Functor.map_id, Category.id_comp]
  apply (cancel_epi (μ (T g) ((J).obj Z) ((J).obj W))).mp
  rw [μ_δ_assoc]
  exact (s.μ_u g Z W).symm


/-- The equivariant lift of restriction is strong monoidal. -/
@[instance_reducible] def comparisonMonoidal :
    letI := s.tensorAction
    s.comparison.Monoidal := by
  letI := s.tensorAction
  refine Functor.CoreMonoidal.toMonoidal {
    εIso := s.comparisonUnit
    μIso := s.comparisonTensor
    μIso_hom_natural_left := ?_
    μIso_hom_natural_right := ?_
    associativity := ?_
    left_unitality := ?_
    right_unitality := ?_ }
  · intro X Y f Z
    apply EquivariantObject.Hom.ext
    change ((J).map f ⊗ₘ 𝟙 ((J).obj Z)) ≫ 𝟙 _ = 𝟙 _ ≫ (J).map (f ▷ Z)
    rw [tensorHom_id, Category.comp_id, Category.id_comp]
    rfl
  · intro X Y Z f
    apply EquivariantObject.Hom.ext
    change (𝟙 ((J).obj Z) ⊗ₘ (J).map f) ≫ 𝟙 _ = 𝟙 _ ≫ (J).map (Z ◁ f)
    rw [id_tensorHom, Category.comp_id, Category.id_comp]
    rfl
  · intro X Y Z
    apply EquivariantObject.Hom.ext
    change (𝟙 ((J).obj X ⊗ (J).obj Y) ⊗ₘ 𝟙 ((J).obj Z)) ≫ 𝟙 _ ≫ (J).map (α_ X Y Z).hom =
      (α_ ((J).obj X) ((J).obj Y) ((J).obj Z)).hom ≫
        (𝟙 _ ⊗ₘ 𝟙 ((J).obj Y ⊗ (J).obj Z)) ≫ 𝟙 _
    simp only [tensorHom_id, id_whiskerRight, Category.id_comp, Category.comp_id]
    rfl
  · intro X
    apply EquivariantObject.Hom.ext
    change (λ_ ((J).obj X)).hom = (𝟙 (𝟙_ R) ⊗ₘ 𝟙 ((J).obj X)) ≫ 𝟙 _ ≫ (J).map (λ_ X).hom
    simp only [tensorHom_id, id_whiskerRight, Category.id_comp]
    rfl
  · intro X
    apply EquivariantObject.Hom.ext
    change (ρ_ ((J).obj X)).hom = (𝟙 ((J).obj X) ⊗ₘ 𝟙 (𝟙_ R)) ≫ 𝟙 _ ≫ (J).map (ρ_ X).hom
    simp only [tensorHom_id, id_whiskerRight, Category.id_comp]
    rfl

end RelativeTranslation
end CatLib.FusionGrading
