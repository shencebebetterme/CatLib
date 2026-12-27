/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:07:26 +08:00
-/
module

public import CatLib.TensorCategory.Module.BlockMoritaProduct

/-! # Restriction of a monoidal functor on pairs to diagonal blocks

The projected unit is the image of a pair of unit summands. Its inclusion
into the unit of the target uses the inverse unit constraint, so the new
unit comparison on the blocks is the identity.
-/

@[expose] public section
noncomputable section
namespace CatLib.BlockMorita
open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.Monoidal
open scoped CategoryTheory.Prod CatLib.SerreSubcategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 520000
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

section General
variable [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E]
    (J : C × D ⥤ E) [J.Monoidal] {U : C} {V : D}
    (u : Retract U (𝟙_ C)) (v : Retract V (𝟙_ D))

/-- Image of a pair of unit summands. -/
def pairUnit : Retract (J.obj (U,V)) (𝟙_ E) where
  i := J.map (u.i ×ₘ v.i) ≫ (εIso J).inv
  r := (εIso J).hom ≫ J.map (u.r ×ₘ v.r)
  retract := by
    rw [Category.assoc, Iso.inv_hom_id_assoc, ← J.map_comp]
    simp
    exact J.map_id _

local notation "p" => pairUnit J u v

theorem mem_pairBlock {X : C} {Y : D} (hx : block u u X) (hy : block v v Y) :
    block p p (J.obj (X,Y)) := by
  have h₁ : IsIso (J.map ((u.i ×ₘ v.i) ▷ (X,Y))) := by
    have := hx.1
    have := hy.1
    exact J.map_isIso ((asIso (u.i ▷ X)).prod (asIso (v.i ▷ Y))).hom
  have h₂ : IsIso (J.map ((X,Y) ◁ (u.i ×ₘ v.i))) := by
    have : IsIso (X ◁ u.i) := hx.2
    have : IsIso (Y ◁ v.i) := hy.2
    exact J.map_isIso ((asIso (X ◁ u.i)).prod (asIso (Y ◁ v.i))).hom
  have l : IsIso (J.map (u.i ×ₘ v.i) ▷ J.obj (X,Y)) :=
    IsIso.of_isIso_fac_right (μ_natural_left J (u.i ×ₘ v.i) (X,Y))
  have r : IsIso (J.obj (X,Y) ◁ J.map (u.i ×ₘ v.i)) :=
    IsIso.of_isIso_fac_right (μ_natural_right J (X,Y) (u.i ×ₘ v.i))
  constructor
  · simp only [pairUnit, comp_whiskerRight]
    infer_instance
  · unfold column
    simp only [pairUnit, whiskerLeft_comp]
    infer_instance

/-- Restriction of the original functor to the indicated diagonal blocks. -/
def blockPair : Block u u × Block v v ⥤ Block p p :=
  (block p p).lift (((block u u).ι.prod (block v v).ι) ⋙ J)
    (fun a => mem_pairBlock J u v a.1.property a.2.property)

end General

variable (k : Type*) [Field k] [FiniteMultitensorCategory k C] [FiniteMultitensorCategory k D]
    [FiniteMultitensorCategory k E] (J : C × D ⥤ E) [J.Monoidal] {U : C} {V : D}
    (u : Retract U (𝟙_ C)) (v : Retract V (𝟙_ D))

local notation "p" => pairUnit J u v

/-- The restricted tensorator is the original one. -/
@[instance_reducible] def blockPairMonoidal :
    letI := diagonalMonoidal k u
    letI := diagonalMonoidal k v
    letI := diagonalMonoidal k p
    (blockPair J u v).Monoidal := by
  let := diagonalMonoidal k u
  let := diagonalMonoidal k v
  let := diagonalMonoidal k p
  exact Functor.CoreMonoidal.toMonoidal {
    εIso := (block p p).isoMk (Iso.refl _)
    μIso a b := (block p p).isoMk (μIso J (a.1.obj, a.2.obj) (b.1.obj, b.2.obj))
    μIso_hom_natural_left := by
      intro a b f c
      exact (block p p).hom_ext (μ_natural_left J (f.1.hom ×ₘ f.2.hom) (c.1.obj,c.2.obj))
    μIso_hom_natural_right := by
      intro a b c f
      exact (block p p).hom_ext (μ_natural_right J (c.1.obj,c.2.obj) (f.1.hom ×ₘ f.2.hom))
    associativity := by
      intro a b c
      exact (block p p).hom_ext (Functor.LaxMonoidal.associativity J
        (a.1.obj,a.2.obj) (b.1.obj,b.2.obj) (c.1.obj,c.2.obj))
    left_unitality := by
      intro a
      apply (block p p).hom_ext
      let X := (a.1.obj,a.2.obj)
      change (J.map (u.i ×ₘ v.i) ≫ (εIso J).inv) ▷ J.obj X ≫ (λ_ (J.obj X)).hom =
        𝟙 _ ▷ J.obj X ≫ μ J (U,V) X ≫ J.map ((u.i ×ₘ v.i) ▷ X ≫ (λ_ X).hom)
      rw [comp_whiskerRight, id_whiskerRight, Category.id_comp, left_unitality J X, Category.assoc,
        ← comp_whiskerRight_assoc (εIso J).inv, εIso_inv, η_ε,
        id_whiskerRight, Category.id_comp]; erw [μ_natural_left_assoc J (u.i ×ₘ v.i) X, J.map_comp]
    right_unitality := by
      intro a
      apply (block p p).hom_ext
      let X := (a.1.obj,a.2.obj)
      change J.obj X ◁ (J.map (u.i ×ₘ v.i) ≫ (εIso J).inv) ≫ (ρ_ (J.obj X)).hom =
        J.obj X ◁ 𝟙 _ ≫ μ J X (U,V) ≫ J.map (X ◁ (u.i ×ₘ v.i) ≫ (ρ_ X).hom)
      rw [whiskerLeft_comp, whiskerLeft_id, Category.id_comp, right_unitality J X, Category.assoc,
        ← whiskerLeft_comp_assoc _ (εIso J).inv, εIso_inv, η_ε,
        whiskerLeft_id, Category.id_comp]; erw [μ_natural_right_assoc J X (u.i ×ₘ v.i), J.map_comp] }

end CatLib.BlockMorita
