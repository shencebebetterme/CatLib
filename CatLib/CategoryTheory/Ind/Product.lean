/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:07:53 +08:00
-/
module

public import CatLib.CategoryTheory.Ind.RightAdjoint
public import CatLib.CategoryTheory.Monoidal.Duality.TensorAdjoints
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-! # Tensor products of ind-objects by extension in two variables

For points x : A → X and y : B → Y the universal map `pair x y` has source
the representable associated to A ⊗ B. These maps determine morphisms out
of the product, also after applying a functor preserving filtered colimits.
-/

@[expose] public section
noncomputable section
namespace CatLib.IndTensor
open CategoryTheory Limits Opposite MonoidalCategory
set_option backward.isDefEq.respectTransparency false
universe u v w
variable {C : Type u} [SmallCategory C]
local notation "J" => Ind.yoneda (C := C)
variable [HasFiniteColimits C] [MonoidalCategory C]
    {A A' B B' D : C} {X X' Y Y' Z : Ind C}


/-- The tensor product of representables as a curried functor. -/
def left : C ⥤ C ⥤ Ind C :=
  tensoringLeft C ⋙ (CategoryTheory.Functor.whiskeringRight C C _).obj (J)

/-- Extend the first variable. -/
abbrev factors (X : Ind C) : C ⥤ Ind C := (extend left).obj X

/-- The object obtained by extending both variables. -/
abbrev product (X Y : Ind C) := (extend (factors X)).obj Y

/-- Tensor two points. -/
def pair (x : (J).obj A ⟶ X) (y : (J).obj B ⟶ Y) :
    (J).obj (A ⊗ B) ⟶ product X Y :=
  (leg left x).app B ≫ leg (factors X) y

instance pair_id_isIso (A B : C) :
    IsIso (pair (𝟙 ((J).obj A)) (𝟙 ((J).obj B))) := by
  unfold pair
  infer_instance

@[reassoc] theorem pair_pre_left (f : A' ⟶ A) (x : (J).obj A ⟶ X) (y : (J).obj B ⟶ Y) :
    (J).map (f ▷ B) ≫ pair x y = pair ((J).map f ≫ x) y := by
  have eq := congrArg (fun t => t.app B) (leg_pre left f x)
  change (J).map (f ▷ B) ≫ (leg left x).app B = _ at eq
  rw [pair, pair, ← Category.assoc, eq]

@[reassoc] theorem pair_pre_right (f : B' ⟶ B) (x : (J).obj A ⟶ X) (y : (J).obj B ⟶ Y) :
    (J).map (A ◁ f) ≫ pair x y = pair x ((J).map f ≫ y) := by
  have eq : (J).map (A ◁ f) ≫ (leg left x).app B =
      (leg left x).app B' ≫ (factors X).map f := (leg left x).naturality f
  rw [pair, pair, ← Category.assoc, eq, Category.assoc, leg_pre]

@[reassoc] theorem pair_pre (a : A' ⟶ A) (b : B' ⟶ B)
    (x : (J).obj A ⟶ X) (y : (J).obj B ⟶ Y) :
    (J).map (a ⊗ₘ b) ≫ pair x y = pair ((J).map a ≫ x) ((J).map b ≫ y) := by
  rw [tensorHom_def, Functor.map_comp, Category.assoc, pair_pre_right, pair_pre_left]

@[reassoc] theorem pair_post_right (x : (J).obj A ⟶ X) (y : (J).obj B ⟶ Y) (g : Y ⟶ Y') :
    pair x y ≫ (extend (factors X)).map g = pair x (y ≫ g) := by
  rw [pair, pair, Category.assoc, leg_post]

/-- Every point of a tensor product factors through two finite stages. -/
theorem exists_pair {S : C} (f : (J).obj S ⟶ product X Y) :
    ∃ (A B : C) (x : (J).obj A ⟶ X) (y : (J).obj B ⟶ Y) (v : S ⟶ A ⊗ B),
      (J).map v ≫ pair x y = f := by
  let : IsFinitelyPresentable.{u} ((J).obj S) :=
    isFinitelyPresentable_iff_preservesFilteredColimitsOfSize.mpr (preservesFiltered S)
  obtain ⟨b, g, h⟩ := IsFinitelyPresentable.exists_hom_of_isColimit
    ((J).pointwiseLeftKanExtensionIsPointwiseLeftKanExtension (factors X) Y) f
  obtain ⟨a, v, hv⟩ := IsFinitelyPresentable.exists_hom_of_isColimit
    (isColimitOfPreserves ((evaluation C (Ind C)).obj b.left)
      ((J).pointwiseLeftKanExtensionIsPointwiseLeftKanExtension left X)) g
  change (J).obj S ⟶ (J).obj (a.left ⊗ b.left) at v
  refine ⟨a.left, b.left, a.hom, b.hom, (J).preimage v, ?_⟩
  rw [Functor.map_preimage, pair, ← Category.assoc]
  exact (congrArg (· ≫ leg (factors X) b.hom) hv).trans h

variable {E : Type v} [Category.{u} E] (G : Ind C ⥤ E) [PreservesFilteredColimits G] {W : E}

/-- Testing a morphism by points in each tensor factor. -/
theorem pair_ext {f g : G.obj (product X Y) ⟶ W}
    (h : ∀ (A B : C) (x : (J).obj A ⟶ X) (y : (J).obj B ⟶ Y),
      G.map (pair x y) ≫ f = G.map (pair x y) ≫ g) : f = g := by
  apply leg_ext (factors X) G
  intro B y
  apply leg_ext left ((evaluation C (Ind C)).obj B ⋙ G)
  intro A x
  have hh := h A B x y
  rw [pair, G.map_comp, Category.assoc, Category.assoc] at hh
  exact hh

theorem product_ext {f g : product X Y ⟶ Z}
    (h : ∀ (A B : C) (x : (J).obj A ⟶ X) (y : (J).obj B ⟶ Y),
      pair x y ≫ f = pair x y ≫ g) : f = g :=
  pair_ext (𝟭 _) h

variable (s : ∀ (A B : C), (Ind.yoneda.obj A ⟶ X) → (Ind.yoneda.obj B ⟶ Y) →
      (G.obj (Ind.yoneda.obj (A ⊗ B)) ⟶ W))
    (l : ∀ (A A' B : C) (a : A' ⟶ A) (x : Ind.yoneda.obj A ⟶ X) (y : Ind.yoneda.obj B ⟶ Y),
      G.map (Ind.yoneda.map (a ▷ B)) ≫ s A B x y = s A' B (Ind.yoneda.map a ≫ x) y)
    (r : ∀ (A B B' : C) (b : B' ⟶ B) (x : Ind.yoneda.obj A ⟶ X) (y : Ind.yoneda.obj B ⟶ Y),
      G.map (Ind.yoneda.map (A ◁ b)) ≫ s A B x y = s A B' x (Ind.yoneda.map b ≫ y))

/-- Assemble a map from its values on pairs of points. -/
def pairDesc : G.obj (product X Y) ⟶ W :=
  legDesc (factors X) G
    (fun B y => legDesc left ((evaluation C (Ind C)).obj B ⋙ G)
      (fun A x => s A B x y) (fun A A' a x => l A' A B a x y)) (by
      intro B' B b y
      apply leg_ext left ((evaluation C (Ind C)).obj B' ⋙ G)
      intro A x
      rw [← Category.assoc, leg_legDesc left]
      change (G.map ((leg left x).app B') ≫ G.map ((factors X).map b)) ≫ _ = _
      have eq : (leg left x).app B' ≫ (factors X).map b =
          (J).map (A ◁ b) ≫ (leg left x).app B := (leg left x).naturality b |>.symm
      rw [← G.map_comp, eq, G.map_comp, Category.assoc]
      have h := leg_legDesc left ((evaluation C (Ind C)).obj B ⋙ G) (fun A x => s A B x y)
        (fun A A' a x => l A' A B a x y) x
      erw [h, r])

@[reassoc] theorem pair_pairDesc (x : (J).obj A ⟶ X) (y : (J).obj B ⟶ Y) :
    G.map (pair x y) ≫ pairDesc G s l r = s A B x y := by
  rw [pair, G.map_comp, Category.assoc, pairDesc, leg_legDesc]
  exact leg_legDesc left ((evaluation C (Ind C)).obj B ⋙ G) _ _ x

variable (X) in
theorem factors_preservesFiniteColimits [LeftRigidCategory C] :
    PreservesFiniteColimits (factors X) := by
  constructor
  intro K _ _
  apply (ObjectProperty.preservesColimitsOfShape K).prop_of_isColimit
    ((J).pointwiseLeftKanExtensionIsPointwiseLeftKanExtension left X)
  intro t
  exact inferInstanceAs (PreservesColimitsOfShape K (tensorLeft t.left ⋙ (J)))

theorem product_leftAdjoint [LeftRigidCategory C] (X : Ind C) :
    (extend (factors X)).IsLeftAdjoint := by
  let := factors_preservesFiniteColimits X
  exact extend_leftAdjoint _

end CatLib.IndTensor
