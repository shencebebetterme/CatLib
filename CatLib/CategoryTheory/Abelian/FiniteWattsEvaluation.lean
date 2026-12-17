/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 17:39:34 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.Deligne
public import CatLib.CategoryTheory.Abelian.FiniteBimodule
public import CatLib.CategoryTheory.Abelian.TensorAdjunction

/-!
# Evaluation at the regular module (EGNO 2.5.4)

For a right exact additive functor, a transformation out of it is determined
by its component at a projective generator. A map at the generator extends
precisely when it intertwines the two actions of its endomorphism ring.
For the regular left module, these are exactly the right actions of the algebra.
-/

@[expose] public section
noncomputable section

namespace CatLib

open CategoryTheory Limits
open scoped ModuleCat
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

namespace TensorPresentation

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    (P : C) {F G : C ⥤ D} [F.Additive] [PreservesFiniteColimits F]

/-- Equality at a generator detects equality of transformations out of
a right exact additive functor. -/
theorem natTrans_ext (gen : GeneratesByFiniteSums P) {α β : F ⟶ G}
    (h : α.app P = β.app P) : α = β := by
  refine NatTrans.ext (funext fun X => hom_ext_of_generates P F gen ?_)
  intro x
  rw [α.naturality, β.naturality, h]

/-- A map commuting with all endomorphisms of the projective generator
extends uniquely to a natural transformation. Only the source functor
needs to be right exact. -/
theorem existsUnique_natTrans [Projective P] [G.Additive] (gen : GeneratesByFiniteSums P)
    (p : F.obj P ⟶ G.obj P) (hp : ∀ a : P ⟶ P, F.map a ≫ p = p ≫ G.map a) :
    ∃! α : F ⟶ G, α.app P = p := by
  have desc (X : C) : ∃! t : F.obj X ⟶ G.obj X, ∀ x : P ⟶ X, F.map x ≫ t = p ≫ G.map x := by
    let b := (Preadditive.leftComp (G.obj X) p).comp (G.mapAddHom (X := P) (Y := X))
    apply existsUnique_desc P F gen b
    intro a x
    change p ≫ G.map (a ≫ x) = F.map a ≫ p ≫ G.map x
    rw [G.map_comp, ← Category.assoc, ← hp, Category.assoc]
  choose t ht using fun X => (desc X).exists
  have nat {X Y : C} (f : X ⟶ Y) : F.map f ≫ t Y = t X ≫ G.map f := by
    apply hom_ext_of_generates P F gen
    intro x
    rw [← F.map_comp_assoc, ht, G.map_comp, ← Category.assoc (F.map x), ht, Category.assoc]
  have hP : t P = p := by simpa using ht P (𝟙 P)
  exact ⟨⟨t, @nat⟩, hP, fun α hα => natTrans_ext P gen (hα.trans hP.symm)⟩

end TensorPresentation

namespace FiniteEilenbergWatts
universe u
variable (k A : Type u) [Field k] [Ring A] [Algebra k A] [IsNoetherianRing A]

/-- Right exact linear endofunctors on finitely generated left modules. -/
abbrev RightExactEnd := RightExactLinearFunctor k (FGModuleCat.{u} A) (FGModuleCat.{u} A)

/-- Additivity follows from the preservation of finite colimits. -/
theorem rightExactEnd_additive (F : RightExactEnd k A) : F.obj.Additive :=
  rightExactFunctor_le_additiveFunctor _ _ _ F.property.1

/-- Right multiplication on the regular module induces the commuting
right action on the value of the functor. -/
def evaluationAction (F : RightExactEnd k A) : Aᵐᵒᵖ →ₐ[k] End (F.obj.obj (regular A)) := by
  have : F.obj.Linear k := F.property.2
  have : PreservesFiniteColimits F.obj := F.property.1
  have := rightExactEnd_additive k A F
  refine { toRingHom := rightAction (canonical F.obj), commutes' := ?_ }
  intro r
  apply End.ext
  have h : (regularEnd A (.op (algebraMap k A r))).asHom = r • 𝟙 (regular A) := by
    rw [← scalar_eq_smul_id]
    exact FGModuleCat.hom_ext (LinearMap.ext fun a => (Algebra.commutes r (a : A)).symm)
  change F.obj.map (regularEnd A (.op (algebraMap k A r))).asHom = r • 𝟙 _
  rw [h, F.obj.map_smul, F.obj.map_id]

/-- Evaluation at the regular module, with its right action from functoriality. -/
def evaluation : RightExactEnd k A ⥤ FiniteBimodule k A where
  obj F := ⟨F.obj.obj (regular A), evaluationAction k A F⟩
  map α := ⟨α.hom.app (regular A), fun a => α.hom.naturality (regularEnd A a).asHom⟩
  map_id _ := FiniteBimodule.hom_ext rfl
  map_comp _ _ := FiniteBimodule.hom_ext rfl

@[simp] theorem evaluation_obj_V (F : RightExactEnd k A) :
    ((evaluation k A).obj F).V = F.obj.obj (regular A) := rfl

@[simp] theorem evaluation_obj_action (F : RightExactEnd k A) (a : Aᵐᵒᵖ) :
    (((evaluation k A).obj F).action a).asHom =
      F.obj.map (regularEnd A a).asHom := rfl

@[simp] theorem evaluation_map_hom {F G : RightExactEnd k A} (α : F ⟶ G) :
    ((evaluation k A).map α).hom = α.hom.app (regular A) := rfl

/-- A map of coefficient bimodules extends uniquely to all finitely generated
modules, since every endomorphism of the regular module is a right multiplication. -/
theorem existsUnique_extension {F G : RightExactEnd k A}
    (p : (evaluation k A).obj F ⟶ (evaluation k A).obj G) :
    ∃! α : F ⟶ G, (evaluation k A).map α = p := by
  have := regular_projective A
  have := rightExactEnd_additive k A F
  have := rightExactEnd_additive k A G
  have : PreservesFiniteColimits F.obj := F.property.1
  have comm (f : regular A ⟶ regular A) : F.obj.map f ≫ p.hom = p.hom ≫ G.obj.map f := by
    obtain ⟨a, ha⟩ := (regularEnd A).surjective (End.of f)
    have eq : f = (regularEnd A a).asHom := congrArg End.asHom ha.symm
    rw [eq]
    exact p.comm a
  obtain ⟨α, hα, uniq⟩ := TensorPresentation.existsUnique_natTrans (regular A)
    (F := F.obj) (G := G.obj) (regular_generates A) p.hom comm
  refine ⟨ObjectProperty.homMk α, FiniteBimodule.hom_ext hα, fun β hβ => ?_⟩
  exact ObjectProperty.hom_ext _ (uniq β.hom (congrArg FiniteBimodule.Hom.hom hβ))

/-- The fully faithful part of the finite Eilenberg–Watts equivalence. -/
def evaluationFullyFaithful : (evaluation k A).FullyFaithful where
  preimage p := (existsUnique_extension k A p).choose
  map_preimage p := (existsUnique_extension k A p).choose_spec.1
  preimage_map α := ((existsUnique_extension k A ((evaluation k A).map α)).choose_spec.2 α rfl).symm

instance evaluation_full : (evaluation k A).Full := (evaluationFullyFaithful k A).full

instance evaluation_faithful : (evaluation k A).Faithful := (evaluationFullyFaithful k A).faithful

end FiniteEilenbergWatts
end CatLib
