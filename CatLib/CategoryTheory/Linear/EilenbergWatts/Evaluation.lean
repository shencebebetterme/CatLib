/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 00:02:41 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.EilenbergWatts.Colimits
public import CatLib.CategoryTheory.Linear.EilenbergWatts.CentralBimodule
public import CatLib.CategoryTheory.Abelian.ModuleEilenbergWatts
public import CatLib.CategoryTheory.Abelian.RightExactMonoidal

/-! # Evaluation at the regular module

For a right exact linear endofunctor `F` preserving filtered colimits,
right multiplications on `A` make `F(A)` a central bimodule. The tensor
presentation of `F` extends every bimodule morphism at `A` uniquely to
a natural transformation.
-/

@[expose] public section
noncomputable section
namespace CatLib.ModuleEilenbergWatts
open CategoryTheory Limits MonoidalCategory
open scoped ModuleCat
set_option backward.isDefEq.respectTransparency false
universe u

/-- The regular left module as generator. -/
abbrev regular (A : Type u) [Ring A] : ModuleCat.{u} A := ModuleCat.of A A

variable {k A : Type u} [Field k] [Ring A] [Algebra k A]

/-- Evaluation at one in the regular left module. -/
def elementEquiv (X : ModuleCat A) : X ≃+ (regular A ⟶ X) where
  toFun := element
  invFun f := f.hom 1
  left_inv x := one_smul A x
  right_inv f := ModuleCat.hom_ext (LinearMap.ext_ring (one_smul A (f.hom 1)))
  map_add' x y := ModuleCat.hom_ext (LinearMap.ext fun a => smul_add a x y)

/-- Every endomorphism of the regular module is right multiplication. -/
def regularEnd (A : Type u) [Ring A] : Aᵐᵒᵖ ≃+* End (regular A) :=
  (RingEquiv.moduleEndSelf A).trans (ModuleCat.endRingEquiv (regular A)).symm

theorem regularEnd_comp (X : ModuleCat A) (x : X) (a : A) :
    (regularEnd A (.op a)).asHom ≫ elementEquiv X x = elementEquiv X (a • x) :=
  ModuleCat.hom_ext (LinearMap.ext fun b => mul_smul b a x)

section Evaluation
variable (k A)
attribute [local instance] compositionMonoidalCategory

/-- The exact hypotheses of EGNO 2.5.5. -/
def continuousRightExact : ObjectProperty (ModuleCat.{u} A ⥤ ModuleCat.{u} A) :=
  fun F => rightExactLinear k _ _ F ∧ PreservesFilteredColimits F

/-- Right exact linear endofunctors commuting with all small filtered colimits. -/
abbrev RightExactEnd := (continuousRightExact k A).FullSubcategory

local instance : (continuousRightExact k A).IsMonoidal where
  prop_unit := ⟨⟨inferInstanceAs (PreservesFiniteColimits (𝟭 (ModuleCat.{u} A))),
    inferInstanceAs ((𝟭 (ModuleCat.{u} A)).Linear k)⟩,
    inferInstanceAs (PreservesFilteredColimits (𝟭 (ModuleCat.{u} A)))⟩
  prop_tensor F G hF hG := by
    have : PreservesFilteredColimits F := hF.2
    have : PreservesFilteredColimits G := hG.2
    exact ⟨rightExactLinear_comp k _ (F := G) (G := F) hG.1 hF.1,
      inferInstanceAs (PreservesFilteredColimits (G ⋙ F))⟩

instance : MonoidalCategory (RightExactEnd k A) :=
  ObjectProperty.fullMonoidalSubcategory (continuousRightExact k A)

theorem rightExactEnd_additive (F : RightExactEnd k A) : F.obj.Additive :=
  rightExactFunctor_le_additiveFunctor _ _ _ F.property.1.1

theorem rightExactEnd_preserves (F : RightExactEnd k A) : PreservesColimits F.obj := by
  have : PreservesFiniteColimits F.obj := F.property.1.1
  have : PreservesFilteredColimits F.obj := F.property.2
  exact preservesColimits F.obj

/-- Right multiplication on the regular module induces the commuting
right action on the value of the functor. -/
def evaluationAction (F : RightExactEnd k A) : Aᵐᵒᵖ →ₐ[k] End (F.obj.obj (regular A)) := by
  have : F.obj.Linear k := F.property.1.2
  have := rightExactEnd_additive k A F
  refine {
    toRingHom := (TensorPresentation.mapAction (regular A) F.obj).comp (regularEnd A).toRingHom
    commutes' := ?_ }
  intro r
  apply End.ext
  change F.obj.map (regularEnd A (.op (algebraMap k A r))).asHom = r • 𝟙 _
  refine (congrArg F.obj.map ?_).trans ((F.obj.map_smul r (𝟙 (regular A))).trans ?_)
  · apply ModuleCat.hom_ext
    refine LinearMap.ext fun a => ?_
    exact (Algebra.commutes r (show A from a)).symm
  · rw [F.obj.map_id]

/-- Evaluation at the regular module, with its right action from functoriality. -/
def evaluation : RightExactEnd k A ⥤ CentralBimodule k A where
  obj F := ⟨F.obj.obj (regular A), evaluationAction k A F⟩
  map α := ⟨α.hom.app (regular A), fun a => α.hom.naturality (regularEnd A a).asHom⟩
  map_id _ := CentralBimodule.hom_ext rfl
  map_comp _ _ := CentralBimodule.hom_ext rfl

@[simp] theorem evaluation_obj_V (F : RightExactEnd k A) :
    ((evaluation k A).obj F).V = F.obj.obj (regular A) := rfl

@[simp] theorem evaluation_obj_action (F : RightExactEnd k A) (a : Aᵐᵒᵖ) :
    (((evaluation k A).obj F).action a).asHom =
      F.obj.map (regularEnd A a).asHom := rfl

@[simp] theorem evaluation_map_hom {F G : RightExactEnd k A} (α : F ⟶ G) :
    ((evaluation k A).map α).hom = α.hom.app (regular A) := rfl

instance evaluation_additive : (evaluation k A).Additive where map_add := rfl
instance evaluation_linear : (evaluation k A).Linear k where map_smul _ _ := rfl

/-- An intertwining map at the regular module has a unique extension. -/
theorem existsUnique_extension {F G : RightExactEnd k A}
    (p : (evaluation k A).obj F ⟶ (evaluation k A).obj G) :
    ∃! α : F ⟶ G, (evaluation k A).map α = p := by
  have := rightExactEnd_additive k A F
  have := rightExactEnd_additive k A G
  have := rightExactEnd_preserves k A F
  let T := presentation F.obj
  have comm (f : regular A ⟶ regular A) : F.obj.map f ≫ p.hom = p.hom ≫ G.obj.map f := by
    obtain ⟨a, ha⟩ := (regularEnd A).surjective (End.of f)
    rw [show f = (regularEnd A a).asHom from congrArg End.asHom ha.symm]
    exact p.comm a
  have desc (X : ModuleCat.{u} A) : ∃ t : F.obj.obj X ⟶ G.obj.obj X,
      ∀ x : regular A ⟶ X, F.obj.map x ≫ t = p.hom ≫ G.obj.map x := by
    let b := (Preadditive.leftComp (G.obj.obj X) p.hom).comp
      (G.obj.mapAddHom (X := regular A) (Y := X))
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
  have hP : t (regular A) = p.hom := by simpa using ht _ (𝟙 (regular A))
  refine ⟨ObjectProperty.homMk ⟨t, @nat⟩, CentralBimodule.hom_ext hP, fun β hβ => ?_⟩
  apply ObjectProperty.hom_ext
  refine NatTrans.ext (funext fun X => T.hom_ext fun x => ?_)
  have e : β.hom.app (regular A) = p.hom := congrArg CentralBimodule.Hom.hom hβ
  exact (β.hom.naturality x).trans ((congrArg (· ≫ G.obj.map x) e).trans (ht X x).symm)

/-- The fully faithful part of the Eilenberg–Watts equivalence. -/
def evaluationFullyFaithful : (evaluation k A).FullyFaithful where
  preimage p := (existsUnique_extension k A p).choose
  map_preimage p := (existsUnique_extension k A p).choose_spec.1
  preimage_map α := ((existsUnique_extension k A ((evaluation k A).map α)).choose_spec.2 α rfl).symm

instance evaluation_full : (evaluation k A).Full := (evaluationFullyFaithful k A).full

instance evaluation_faithful : (evaluation k A).Faithful := (evaluationFullyFaithful k A).faithful

end Evaluation

end CatLib.ModuleEilenbergWatts
