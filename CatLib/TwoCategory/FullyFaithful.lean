/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:37:04 +08:00
-/
module

public import CatLib.TwoCategory.Comparison
public import CatLib.TwoCategory.Detection
public import CatLib.TwoCategory.Descent
public import CatLib.TwoCategory.Resolution

/-! # The comparison at a generator is fully faithful on 2-cells

A module transformation specifies its values after precomposition by
all arrows out of the generator. First glue these cells on inclusions of
a sum. Compatibility with the loop action gives the other components
by additivity. Finally descend along the condensation onto the source.
-/

@[expose] public section
namespace CatLib.TwoCategory.Comparison
open CategoryTheory Bicategory

/-- Two natural transformations out of an additive functor agree at a
retract of a finite sum if they agree at all its summands. -/
theorem app_eq_of_resolution {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] {F H : C ⥤ D} [F.Additive]
    (s t : F ⟶ H) {I : Type*} [Fintype I] {X : C} {Y : I → C}
    (i : ∀ j, X ⟶ Y j) (r : ∀ j, Y j ⟶ X)
    (total : ∑ j, i j ≫ r j = 𝟙 X) (h : ∀ j, s.app (Y j) = t.app (Y j)) :
    s.app X = t.app X := by
  have e : F.map (∑ j, i j ≫ r j) ≫ s.app X = F.map (∑ j, i j ≫ r j) ≫ t.app X := by
    rw [F.map_sum, Preadditive.sum_comp, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [F.map_comp, Category.assoc, s.naturality, h, ← t.naturality, Category.assoc]
  simpa only [total, F.map_id, Category.id_comp] using e

variable {B : Type*} [Bicategory B] {G P X Y : B} {p q : X ⟶ Y} {r : P ⟶ X}

attribute [local instance] action

/-- The component at a composite with a loop is determined by the module constraint. -/
theorem app_comp (t : moduleFunctor G p ⟶ moduleFunctor G q) (a : G ⟶ G) (m : G ⟶ X) :
    t.hom.app (a ≫ m) =
      (α_ a m p).hom ≫ a ◁ t.hom.app m ≫ (α_ a m q).inv := by
  have e : (α_ a m p).inv ≫ t.hom.app (a ≫ m) =
      a ◁ t.hom.app m ≫ (α_ a m q).inv := t.comm a m
  erw [← e, Iso.hom_inv_id_assoc]

/-- Agreement after precomposing by a specific arrow is closed under
further precomposition by loops on the test object. -/
theorem app_comp_of_agree (t : moduleFunctor G p ⟶ moduleFunctor G q)
    (u : r ≫ p ⟶ r ≫ q) (a : G ⟶ G) (b : G ⟶ P)
    (h : t.hom.app (b ≫ r) = (α_ b r p).hom ≫ b ◁ u ≫ (α_ b r q).inv) :
    t.hom.app ((a ≫ b) ≫ r) =
      (α_ (a ≫ b) r p).hom ≫ (a ≫ b) ◁ u ≫ (α_ (a ≫ b) r q).inv := by
  have e : (α_ a b r).hom ▷ p ≫ t.hom.app (a ≫ b ≫ r) =
      t.hom.app ((a ≫ b) ≫ r) ≫ (α_ a b r).hom ▷ q :=
    t.hom.naturality (α_ a b r).hom
  erw [← cancel_mono ((α_ a b r).hom ▷ q), ← e, app_comp, h]
  bicategory

section Additive
variable [∀ X Y : B, Abelian (X ⟶ Y)] [LocallyAdditive B]

/-- Gluing over the inclusions of a direct sum recovers all components. -/
theorem app_of_agree {n : ℕ} (d : DirectSum (fun _ : Fin n => G) P)
    (t : moduleFunctor G p ⟶ moduleFunctor G q) (u : r ≫ p ⟶ r ≫ q)
    (h : ∀ j, t.hom.app (d.ι₀ j ≫ r) =
      (α_ (d.ι₀ j) r p).hom ≫ d.ι₀ j ◁ u ≫ (α_ (d.ι₀ j) r q).inv)
    (b : G ⟶ P)
    (i : ∀ j, b ⟶ (b ≫ d.π j) ≫ d.ι₀ j) (s : ∀ j, (b ≫ d.π j) ≫ d.ι₀ j ⟶ b)
    (total : ∑ j, i j ≫ s j = 𝟙 b) :
    t.hom.app (b ≫ r) = (α_ b r p).hom ≫ b ◁ u ≫ (α_ b r q).inv := by
  let T : postcomp G p ⟶ postcomp G q := t.hom
  let W : postcomp G r ⋙ postcomp G p ⟶ postcomp G r ⋙ postcomp G q :=
    (associatorNatIsoLeft G r p).hom ≫ (postcomposing G P Y).map u ≫
      (associatorNatIsoLeft G r q).inv
  exact app_eq_of_resolution (Functor.whiskerLeft (postcomp G r) T) W i s total
    (fun j => app_comp_of_agree t u (b ≫ d.π j) (d.ι₀ j) (h j))

/-- Each module transformation comes from a unique 2-cell. -/
theorem existsUnique_cell (h : Generates G) (t : moduleFunctor G p ⟶ moduleFunctor G q) :
    ∃! η : p ⟶ q, ∀ a : G ⟶ X, a ◁ η = t.hom.app a := by
  obtain ⟨n, P, ⟨d⟩, ⟨c⟩⟩ := h X
  let w (j : Fin n) : d.ι₀ j ≫ c.f ≫ p ⟶ d.ι₀ j ≫ c.f ≫ q :=
    (α_ (d.ι₀ j) c.f p).inv ≫ t.hom.app (d.ι₀ j ≫ c.f) ≫ (α_ (d.ι₀ j) c.f q).hom
  obtain ⟨u, hu, _⟩ := d.toCoproductCocone.existsUnique_cell (f := c.f ≫ p) (g := c.f ≫ q) w
  have eq (a : G ⟶ X) : a ◁ c.descend u = t.hom.app a := by
    apply c.whisker_descend u (show postcomp G p ⟶ postcomp G q from t.hom) _ a
    intro b
    obtain ⟨i, s, total⟩ := d.resolution b
    refine app_of_agree d t u (fun j => ?_) b i s total
    erw [hu j]
    dsimp only [w]
    erw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  exact ⟨_, eq, fun v hv => h.hom_ext (fun a => (hv a).trans (eq a).symm)⟩

end Additive

variable (k : Type*) [Field k] [∀ X Y : B, Abelian (X ⟶ Y)]
    [∀ X Y : B, Linear k (X ⟶ Y)] [LocallyFiniteSemisimple k B]

theorem faithful (h : Generates G) (X Y : B) : (onHom G k X Y).Faithful where
  map_injective {p q} {s t} e := by
    apply h.hom_ext
    intro a
    exact congrArg (fun z : (onHom G k X Y).obj p ⟶ (onHom G k X Y).obj q =>
      z.hom.hom.app a) e

theorem full (h : Generates G) (X Y : B) : (onHom G k X Y).Full where
  map_surjective {p q} t := by
    obtain ⟨u, hu, _⟩ := existsUnique_cell (p := p) (q := q) h t.hom
    exact ⟨u, ObjectProperty.hom_ext _ (ModuleFunctor.Hom.ext (NatTrans.ext (funext hu)))⟩

/-- The comparison is fully faithful on each hom category at a generator. -/
noncomputable def fullyFaithful (h : Generates G) (X Y : B) : (onHom G k X Y).FullyFaithful :=
  letI := faithful k h X Y
  letI := full k h X Y
  Functor.FullyFaithful.ofFullyFaithful _

end CatLib.TwoCategory.Comparison
