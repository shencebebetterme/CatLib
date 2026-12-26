/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TensorCategory.Subcategory
public import CatLib.TensorCategory.Functor.Equivalence

@[expose] public section
open CatLib
/-! # Gradings of semisimple tensor categories -/

universe w v v' u u' g

namespace CatLib.FusionCategory

open CategoryTheory Limits MonoidalCategory ObjectProperty

variable (C : Type u) [Category.{v} C] [Abelian C] [MonoidalCategory C]

/-- A grading of a semisimple tensor category by a group `G`: a degree for each isomorphism
class of simple objects such that `deg Z = deg X * deg Y` whenever `X`, `Y`, `Z` are simple and
`Z` occurs in `X ⊗ Y`.

-/
@[ext]
structure Grading (C : Type u) [Category.{v} C] [Abelian C] [MonoidalCategory C]
    [MonoidalPreadditive C] [RigidCategory C] [HasSchurDecomposition C] (G : Type g) [Group G] where
  /-- The degree of a class of simple objects. -/
  degree : SimpleClass C → G
  /-- Degrees multiply under the tensor product. -/
  degree_tensor : ∀ (X Y Z : C) [Simple X] [Simple Y] [Simple Z] (f : Z ⟶ X ⊗ Y), f ≠ 0 →
    degree (SimpleClass.of Z) = degree (SimpleClass.of X) * degree (SimpleClass.of Y)

variable {C} [MonoidalPreadditive C] [RigidCategory C] [HasSchurDecomposition C]

namespace Grading

variable {G : Type g} [Group G] (Γ : Grading C G)

/-- The component of degree `g` of a grading: the full subcategory of the objects all whose simple
constituents have degree `g`.

-/
def component (g : G) : ObjectProperty C := fun X =>
  ∀ (Z : C) [Simple Z] (f : Z ⟶ X), f ≠ 0 → Γ.degree (SimpleClass.of Z) = g

/-- A grading is faithful if no component is zero, that is, every group element is the degree of
some simple object.

-/
def IsFaithful : Prop :=
  Function.Surjective Γ.degree

theorem degree_eq_of_component {g : G} {S X : C} [Simple S] (r : Retract S X)
    (h : Γ.component g X) : Γ.degree (SimpleClass.of S) = g :=
  h S r.i fun e => id_nonzero S (by rw [← r.retract, e, zero_comp])

theorem component_simple_iff (g : G) (X : C) [Simple X] :
    Γ.component g X ↔ Γ.degree (SimpleClass.of X) = g := by
  refine ⟨fun h => h X (𝟙 X) (id_nonzero X), fun h Z _ f hf => ?_⟩
  have := isIso_of_hom_simple hf
  rw [← h]
  exact congrArg Γ.degree (SimpleClass.of_eq_iff.2 ⟨asIso f⟩)

section Semisimple

/-- The tensor product carries the components of degrees `g` and `h` into that of degree
`g * h`. -/
theorem component_tensor {g h : G} {X Y : C} (hX : Γ.component g X) (hY : Γ.component h Y) :
    Γ.component (g * h) (X ⊗ Y) := by
  intro Z _ f hf
  obtain ⟨n, S, p, s, hS, hsp, hX'⟩ :=
    (HasSimpleBiproducts.decompose X).exists_total
  obtain ⟨i, hi⟩ : ∃ i, f ≫ p i ▷ Y ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    refine hf ?_
    rw [← Category.comp_id f, ← id_whiskerRight, ← hX', sum_whiskerRight, Preadditive.comp_sum]
    simp [reassoc_of% hall]
  obtain ⟨m, T, q, t, hT, htq, hY'⟩ :=
    (HasSimpleBiproducts.decompose Y).exists_total
  obtain ⟨j, hj⟩ : ∃ j, (f ≫ p i ▷ Y) ≫ S i ◁ q j ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    refine hi ?_
    rw [← Category.comp_id (f ≫ p i ▷ Y), ← whiskerLeft_id, ← hY', whiskerLeft_sum,
      Preadditive.comp_sum]
    simp only [whiskerLeft_comp, ← Category.assoc, hall, zero_comp, Finset.sum_const_zero]
  have := hS i
  have := hT j
  rw [Γ.degree_tensor (S i) (T j) Z _ hj, Γ.degree_eq_of_component ⟨s i, p i, hsp i⟩ hX,
    Γ.degree_eq_of_component ⟨t j, q j, htq j⟩ hY]

/-- Every simple constituent of the unit object has degree `1`. -/
theorem component_one_unit : Γ.component 1 (𝟙_ C) := by
  intro Z _ f hf
  have := mono_of_nonzero_from_simple hf
  obtain ⟨r, rfl⟩ := HasSimpleBiproducts.exists_retract_of_mono f
  obtain ⟨n, S, p, s, hS, hsp, htot⟩ :=
    (HasSimpleBiproducts.decompose (𝟙_ C)).exists_total
  obtain ⟨j, hj⟩ : ∃ j, Z ◁ p j ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    refine id_nonzero Z ?_
    rw [← Category.comp_id (𝟙 Z), ← (ρ_ Z).inv_hom_id, ← Category.id_comp (ρ_ Z).hom,
      ← whiskerLeft_id, ← htot, whiskerLeft_sum]
    simp [hall]
  have := hS j
  have : IsSplitMono (Z ◁ s j ≫ (ρ_ Z).hom) :=
    ⟨⟨⟨(ρ_ Z).inv ≫ Z ◁ p j, by simp [← whiskerLeft_comp, hsp j]⟩⟩⟩
  have : IsSplitMono (r.i ▷ S j ≫ (λ_ (S j)).hom) :=
    ⟨⟨⟨(λ_ (S j)).inv ≫ r.r ▷ S j, by simp [← comp_whiskerRight]⟩⟩⟩
  have hne : 𝟙 (Z ⊗ S j) ≠ 0 := fun e => hj (by rw [← Category.comp_id (Z ◁ p j), e, comp_zero])
  have : IsIso (Z ◁ s j ≫ (ρ_ Z).hom) :=
    isIso_of_mono_of_nonzero fun e => hne ((IsZero.iff_isSplitMono_eq_zero _).2 e |>.eq_of_src _ _)
  have : IsIso (r.i ▷ S j ≫ (λ_ (S j)).hom) :=
    isIso_of_mono_of_nonzero fun e => hne ((IsZero.iff_isSplitMono_eq_zero _).2 e |>.eq_of_src _ _)
  let a := asIso (Z ◁ s j ≫ (ρ_ Z).hom)
  let c := asIso (r.i ▷ S j ≫ (λ_ (S j)).hom)
  have hdeg := Γ.degree_tensor Z (S j) Z a.inv fun e => id_nonzero Z (by
    rw [← a.inv_hom_id, e, zero_comp])
  have hb : SimpleClass.of (S j) = SimpleClass.of Z :=
    SimpleClass.of_eq_iff.2 ⟨c.symm ≪≫ a⟩
  rw [hb] at hdeg
  exact left_eq_mul.1 hdeg

end Semisimple

end Grading

end CatLib.FusionCategory
