/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:09:45 +08:00
-/
module

public import CatLib.CategoryTheory.Ind.Maps

/-! # A tensor factor represented by an original object

For a representable factor it suffices to test at its identity point.
These one-variable forms of the universal property give the unitors.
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


theorem repLeft_ext {f g : product ((J).obj A) Y ⟶ Z}
    (h : ∀ (B : C) (y : (J).obj B ⟶ Y), pair (𝟙 _) y ≫ f = pair (𝟙 _) y ≫ g) :
    f = g := by
  apply leg_ext (factors ((J).obj A)) (𝟭 _)
  intro B y
  apply (cancel_epi ((leg left (𝟙 ((J).obj A))).app B)).mp
  simpa only [pair,Category.assoc] using! h B y

theorem repRight_ext {f g : product X ((J).obj B) ⟶ Z}
    (h : ∀ (A : C) (x : (J).obj A ⟶ X), pair x (𝟙 _) ≫ f = pair x (𝟙 _) ≫ g) :
    f = g := by
  apply (cancel_epi (leg (factors X) (𝟙 ((J).obj B)))).mp
  apply leg_ext left ((evaluation C (Ind C)).obj B)
  intro A x
  simpa only [pair,Category.assoc] using! h A x

section
variable (A) (s : ∀ B : C, (Ind.yoneda.obj B ⟶ Y) → (Ind.yoneda.obj (A ⊗ B) ⟶ Z))
    (h : ∀ (B B' : C) (f : B' ⟶ B) (y : Ind.yoneda.obj B ⟶ Y),
      Ind.yoneda.map (A ◁ f) ≫ s B y = s B' (Ind.yoneda.map f ≫ y))

def repLeftDesc : product ((J).obj A) Y ⟶ Z :=
  legDesc (factors ((J).obj A)) (𝟭 _)
    (fun B y => inv ((leg left (𝟙 ((J).obj A))).app B) ≫ s B y) (by
      intro B' B f y
      let t := leg left (𝟙 ((J).obj A))
      apply (cancel_epi (t.app B')).mp
      rw [Functor.id_map, ← Category.assoc, ← t.naturality, Category.assoc]
      erw [IsIso.hom_inv_id_assoc, IsIso.hom_inv_id_assoc, h])

@[reassoc] theorem pair_repLeftDesc (y : (J).obj B ⟶ Y) :
    pair (𝟙 _) y ≫ repLeftDesc A s h = s B y := by
  rw [pair, Category.assoc, repLeftDesc]
  have e := leg_legDesc (A := B) (factors ((J).obj A)) (𝟭 _)
    (fun B y => inv ((leg left (𝟙 ((J).obj A))).app B) ≫ s B y)
  simp only [Functor.id_map] at e
  erw [e, IsIso.hom_inv_id_assoc]

end

section
variable (B) (s : ∀ A : C, (Ind.yoneda.obj A ⟶ X) → (Ind.yoneda.obj (A ⊗ B) ⟶ Z))
    (h : ∀ (A A' : C) (f : A' ⟶ A) (x : Ind.yoneda.obj A ⟶ X),
      Ind.yoneda.map (f ▷ B) ≫ s A x = s A' (Ind.yoneda.map f ≫ x))

def repRightDesc : product X ((J).obj B) ⟶ Z :=
  inv (leg (factors X) (𝟙 ((J).obj B))) ≫
    legDesc left ((evaluation C (Ind C)).obj B) s (fun A' A f x => h A A' f x)

@[reassoc] theorem pair_repRightDesc (x : (J).obj A ⟶ X) :
    pair x (𝟙 _) ≫ repRightDesc B s h = s A x := by
  rw [pair, Category.assoc, repRightDesc, IsIso.hom_inv_id_assoc]
  exact leg_legDesc left ((evaluation C (Ind C)).obj B) _ _ x

end

/-- Unit of the tensor product on ind-objects. -/
abbrev unit (C : Type u) [SmallCategory C] [MonoidalCategory C] :=
  Ind.yoneda.obj (𝟙_ C)

def leftUnit (X : Ind C) : product (unit C) X ⟶ X :=
  repLeftDesc (𝟙_ C) (fun A x => (J).map (λ_ A).hom ≫ x) (by
    intros
    rw [← Functor.map_comp_assoc, leftUnitor_naturality, Functor.map_comp, Category.assoc])

def rightUnit (X : Ind C) : product X (unit C) ⟶ X :=
  repRightDesc (𝟙_ C) (fun A x => (J).map (ρ_ A).hom ≫ x) (by
    intros
    rw [← Functor.map_comp_assoc, rightUnitor_naturality, Functor.map_comp, Category.assoc])

@[reassoc] theorem pair_leftUnit (x : (J).obj A ⟶ X) :
    pair (𝟙 (unit C)) x ≫ leftUnit X = (J).map (λ_ A).hom ≫ x := by
  rw [leftUnit, pair_repLeftDesc]

@[reassoc] theorem pair_rightUnit (x : (J).obj A ⟶ X) :
    pair x (𝟙 (unit C)) ≫ rightUnit X = (J).map (ρ_ A).hom ≫ x := by
  rw [rightUnit, pair_repRightDesc]

def leftUnitInv (X : Ind C) : X ⟶ product (unit C) X :=
  desc (fun A x => (J).map (λ_ A).inv ≫ pair (𝟙 _) x) (by
    intros
    rw [← Functor.map_comp_assoc, leftUnitor_inv_naturality, Functor.map_comp, Category.assoc,
      pair_pre_right])

def rightUnitInv (X : Ind C) : X ⟶ product X (unit C) :=
  desc (fun A x => (J).map (ρ_ A).inv ≫ pair x (𝟙 _)) (by
    intros
    rw [← Functor.map_comp_assoc, rightUnitor_inv_naturality, Functor.map_comp, Category.assoc,
      pair_pre_left])

def leftUnitIso (X : Ind C) : product (unit C) X ≅ X where
  hom := leftUnit X
  inv := leftUnitInv X
  hom_inv_id := by
    apply repLeft_ext
    intros
    rw [pair_leftUnit_assoc, leftUnitInv, comp_desc, ← Functor.map_comp_assoc, Iso.hom_inv_id,
      (J).map_id, Category.id_comp, Category.comp_id]
  inv_hom_id := by
    apply hom_ext
    intros
    rw [leftUnitInv, comp_desc_assoc, Category.assoc, pair_leftUnit, ← Functor.map_comp_assoc, Iso.inv_hom_id,
      (J).map_id, Category.id_comp, Category.comp_id]

def rightUnitIso (X : Ind C) : product X (unit C) ≅ X where
  hom := rightUnit X
  inv := rightUnitInv X
  hom_inv_id := by
    apply repRight_ext
    intros
    rw [pair_rightUnit_assoc, rightUnitInv, comp_desc, ← Functor.map_comp_assoc, Iso.hom_inv_id,
      (J).map_id, Category.id_comp, Category.comp_id]
  inv_hom_id := by
    apply hom_ext
    intros
    rw [rightUnitInv, comp_desc_assoc, Category.assoc, pair_rightUnit, ← Functor.map_comp_assoc, Iso.inv_hom_id,
      (J).map_id, Category.id_comp, Category.comp_id]

end CatLib.IndTensor
