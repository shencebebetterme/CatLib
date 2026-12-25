/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 15:04:35 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Watts.Universal
public import CatLib.CategoryTheory.Abelian.Watts.Coyoneda
public import CatLib.CategoryTheory.Linear.ModuleObjects.Change


/-! # Evaluation of cocontinuous functors at the regular module

To extend a coefficient map to a natural transformation it suffices
that the source be right exact and preserve direct sums. The target
functor only needs to be additive.
-/

@[expose] public section
noncomputable section
namespace CatLib.Watts
open CategoryTheory Category Limits Opposite
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

universe u v w
variable {S R : Type u} [Ring S] [Ring R]
  {C : Type v} [Category.{u} C] [Abelian C]

open ModuleEilenbergWatts
variable {F : ModuleCat.{u} R ⥤ C}

variable {G : ModuleCat.{u} R ⥤ C}

theorem natTrans_ext (h : Cocontinuous F) {α β : F ⟶ G}
    (e : α.app (regular R) = β.app (regular R)) : α = β := by
  have := h.additive
  obtain ⟨h,h'⟩ := h
  refine NatTrans.ext (funext fun X => (ofRightExact F).hom_ext ?_)
  intro x
  change F.map x ≫ α.app X = F.map x ≫ β.app X
  rw [α.naturality, β.naturality, e]

/-- Every intertwiner on coefficients extends uniquely. -/
theorem existsUnique_extension (h : Cocontinuous F) [G.Additive]
    (p : F.obj (regular R) ⟶ G.obj (regular R))
    (hp : ∀ a : R, F.map (rmul a) ≫ p = p ≫ G.map (rmul a)) :
    ∃! α : F ⟶ G, α.app (regular R) = p := by
  have := h.additive
  have := h.1
  have := h.2
  let P := regular R
  have desc (X : ModuleCat.{u} R) :
      ∃! t : F.obj X ⟶ G.obj X, ∀ x : P ⟶ X, F.map x ≫ t = p ≫ G.map x := by
    let b := (Preadditive.leftComp (G.obj X) p).comp (G.mapAddHom (X := P) (Y := X))
    apply (ofRightExact F).universal b
    intro a x
    obtain ⟨a,rfl⟩ := (evalOne (regular R)).symm.surjective a
    change p ≫ G.map (rmul a ≫ x) = F.map (rmul a) ≫ p ≫ G.map x
    rw [G.map_comp, ← assoc, ← hp, assoc]
  choose t ht using fun X => (desc X).exists
  have nat {X Y : ModuleCat.{u} R} (f : X ⟶ Y) : F.map f ≫ t Y = t X ≫ G.map f := by
    apply (ofRightExact F).hom_ext
    intro x
    change F.map x ≫ F.map f ≫ t Y = F.map x ≫ t X ≫ G.map f
    rw [← F.map_comp_assoc, ht, G.map_comp, ← assoc (F.map x), ht, assoc]
  have hP : t P = p := by simpa [P] using ht P (𝟙 P)
  exact ⟨⟨t,@nat⟩,hP,fun α hα => natTrans_ext h (hα.trans hP.symm)⟩

variable (R C)

abbrev cocontinuousProperty : ObjectProperty (ModuleCat.{u} R ⥤ C) := Cocontinuous

/-- Evaluation at R, including the right action. -/
def evaluation : (cocontinuousProperty R C).FullSubcategory ⥤ ModuleObjects ℤ Rᵐᵒᵖ C where
  obj F :=
    have := Cocontinuous.additive F.property
    withRightAction (F.obj.obj (regular R)) (rightAction F.obj)
  map η := ⟨η.hom.app (regular R), fun a => η.hom.naturality (rmul a.unop)⟩
  map_id _ := ModuleObjects.ext rfl
  map_comp _ _ := ModuleObjects.ext rfl

theorem evaluation_extension {X Y : (cocontinuousProperty R C).FullSubcategory}
    (p : (evaluation R C).obj X ⟶ (evaluation R C).obj Y) :
    ∃! α : X ⟶ Y, (evaluation R C).map α = p := by
  have := Cocontinuous.additive Y.property
  obtain ⟨α,hα,h⟩ := existsUnique_extension (F := X.obj) (G := Y.obj) X.property
    (ModuleObjects.hom p) (fun a => ModuleObjects.comm p (.op a))
  refine ⟨ObjectProperty.homMk α,ModuleObjects.ext hα,fun β hβ => ?_⟩
  exact ObjectProperty.hom_ext _ (h β.hom (congrArg ModuleObjects.hom hβ))

def evaluationFullyFaithful : (evaluation R C).FullyFaithful where
  preimage p := (evaluation_extension R C p).choose
  map_preimage p := (evaluation_extension R C p).choose_spec.1
  preimage_map α := ((evaluation_extension R C ((evaluation R C).map α)).choose_spec.2 α rfl).symm

variable [HasLimits C] [WellPowered.{u} C] [HasCoseparator C]

/-- The essential inverse on objects sends a right module object to its
tensor functor. The isomorphism respects the right action. -/
def evaluationIso (B : ModuleObjects ℤ Rᵐᵒᵖ C) :
    B ≅ (evaluation R C).obj ⟨tensor B.obj (action B),tensor_cocontinuous _ _⟩ :=
  ModuleObjects.isoOfUnderlying (regularIso B.obj (action B))
    (fun a => (regularIso_comm B.obj (action B) a.unop).symm)

/-- The tensor form of Watts's theorem, including all natural transformations. -/
def tensorEquivalence :
    (cocontinuousProperty R C).FullSubcategory ≌ ModuleObjects ℤ Rᵐᵒᵖ C := by
  have := (evaluationFullyFaithful R C).full
  have := (evaluationFullyFaithful R C).faithful
  have : (evaluation R C).EssSurj := ⟨fun B => ⟨_,⟨(evaluationIso R C B).symm⟩⟩⟩
  have : (evaluation R C).IsEquivalence := {}
  exact (evaluation R C).asEquivalence

end CatLib.Watts
