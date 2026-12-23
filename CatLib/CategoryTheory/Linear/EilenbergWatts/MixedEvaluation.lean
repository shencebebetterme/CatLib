/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 21:50:00 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.EilenbergWatts.Evaluation
public import CatLib.CategoryTheory.Linear.EilenbergWatts.Mixed

/-! # Evaluation of functors between module categories over different algebras

For a cocontinuous linear functor from B-modules to A-modules, all
natural transformations are determined by the (A,B)-bimodule at B.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleEilenbergWatts.Mixed
open CategoryTheory Limits
open scoped ModuleCat
set_option backward.isDefEq.respectTransparency false
universe u
variable (k A B : Type u) [Field k] [Ring A] [Ring B] [Algebra k A] [Algebra k B]

def continuous : ObjectProperty (ModuleCat.{u} B ⥤ ModuleCat.{u} A) :=
  fun F => (F.Additive ∧ F.Linear k) ∧ PreservesColimits F

abbrev Arrows := (continuous k A B).FullSubcategory

/-- Right multiplication on the regular module induces the commuting
right action on the value of the functor. -/
def evaluationAction (F : Arrows k A B) : Bᵐᵒᵖ →ₐ[k] End (F.obj.obj (regular B)) := by
  have : F.obj.Linear k := F.property.1.2
  have := F.property.1.1
  refine {
    toRingHom := (TensorPresentation.mapAction (regular B) F.obj).comp (regularEnd B).toRingHom
    commutes' := ?_ }
  intro r
  apply End.ext
  change F.obj.map (regularEnd B (.op (algebraMap k B r))).asHom = r • 𝟙 _
  refine (congrArg F.obj.map ?_).trans ((F.obj.map_smul r (𝟙 (regular B))).trans ?_)
  · apply ModuleCat.hom_ext
    refine LinearMap.ext fun a => ?_
    exact (Algebra.commutes r (show B from a)).symm
  · rw [F.obj.map_id]

/-- Evaluation at the regular module, with its right action from functoriality. -/
def evaluation : Arrows k A B ⥤ Mixed k A B where
  obj F := ⟨F.obj.obj (regular B), evaluationAction k A B F⟩
  map α := ⟨α.hom.app (regular B), fun a => α.hom.naturality (regularEnd B a).asHom⟩
  map_id _ := hom_ext rfl
  map_comp _ _ := hom_ext rfl

@[simp] theorem evaluation_obj_V (F : Arrows k A B) :
    ((evaluation k A B).obj F).V = F.obj.obj (regular B) := rfl

@[simp] theorem evaluation_obj_action (F : Arrows k A B) (a : Bᵐᵒᵖ) :
    (((evaluation k A B).obj F).action a).asHom =
      F.obj.map (regularEnd B a).asHom := rfl

@[simp] theorem evaluation_map_hom {F G : Arrows k A B} (α : F ⟶ G) :
    ((evaluation k A B).map α).hom = α.hom.app (regular B) := rfl

instance evaluation_additive : (evaluation k A B).Additive where map_add := rfl
instance evaluation_linear : (evaluation k A B).Linear k where map_smul _ _ := rfl

/-- An intertwining map at the regular module has a unique extension. -/
theorem existsUnique_extension {F G : Arrows k A B}
    (p : (evaluation k A B).obj F ⟶ (evaluation k A B).obj G) :
    ∃! α : F ⟶ G, (evaluation k A B).map α = p := by
  have := F.property.1.1
  have := G.property.1.1
  have := F.property.2
  let T := presentation F.obj
  have comm (f : regular B ⟶ regular B) : F.obj.map f ≫ p.hom = p.hom ≫ G.obj.map f := by
    obtain ⟨a, ha⟩ := (regularEnd B).surjective (End.of f)
    rw [show f = (regularEnd B a).asHom from congrArg End.asHom ha.symm]
    exact p.comm a
  have desc (X : ModuleCat.{u} B) : ∃ t : F.obj.obj X ⟶ G.obj.obj X,
      ∀ x : regular B ⟶ X, F.obj.map x ≫ t = p.hom ≫ G.obj.map x := by
    let b := (Preadditive.leftComp (G.obj.obj X) p.hom).comp
      (G.obj.mapAddHom (X := regular B) (Y := X))
    apply (T.universal b ?_).exists
    intro a x
    change p.hom ≫ G.obj.map (a ≫ x) = F.obj.map a ≫ p.hom ≫ G.obj.map x
    rw [G.obj.map_comp, ← Category.assoc, ← comm, Category.assoc]
  choose t ht using desc
  have nat {X Y} (f : X ⟶ Y) : F.obj.map f ≫ t Y = t X ≫ G.obj.map f := by
    apply T.hom_ext
    intro x
    change F.obj.map x ≫ _ = F.obj.map x ≫ _
    rw [← F.obj.map_comp_assoc, ht, G.obj.map_comp, ← Category.assoc (F.obj.map x), ht,
      Category.assoc]
  have hP : t (regular B) = p.hom := by simpa using ht _ (𝟙 (regular B))
  refine ⟨ObjectProperty.homMk ⟨t, @nat⟩, hom_ext hP, fun β hβ => ?_⟩
  apply ObjectProperty.hom_ext
  refine NatTrans.ext (funext fun X => T.hom_ext fun x => ?_)
  have e : β.hom.app (regular B) = p.hom := congrArg Mixed.Hom.hom hβ
  exact (β.hom.naturality x).trans ((congrArg (· ≫ G.obj.map x) e).trans (ht X x).symm)

/-- The fully faithful part of the Eilenberg–Watts equivalence. -/
def evaluationFullyFaithful : (evaluation k A B).FullyFaithful where
  preimage p := (existsUnique_extension k A B p).choose
  map_preimage p := (existsUnique_extension k A B p).choose_spec.1
  preimage_map α := ((existsUnique_extension k A B ((evaluation k A B).map α)).choose_spec.2 α rfl).symm

instance evaluation_full : (evaluation k A B).Full := (evaluationFullyFaithful k A B).full

instance evaluation_faithful : (evaluation k A B).Faithful := (evaluationFullyFaithful k A B).faithful


end CatLib.ModuleEilenbergWatts.Mixed
