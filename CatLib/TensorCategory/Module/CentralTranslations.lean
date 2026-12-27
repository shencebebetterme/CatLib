/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:53:41 +08:00
-/
module

public import CatLib.TensorCategory.Module.RegularBimoduleCenter
public import CatLib.CategoryTheory.Monoidal.RelativeCenterTransport

/-! # Recovering full families of central objects from bimodule endofunctors

Evaluation at the tensor unit computes the forgetful functor on central
objects. Consequently fullness on a family and closure under tensor products
can be checked instead on regular bimodule endofunctors.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite
open Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

variable {I C J : Type*} [Category* C] [Category* J] [MonoidalCategory J]

/-- A tensor-closed family, up to isomorphism, on which a given functor is full. -/
structure FullTensorFamily (U : J ⥤ C) (T : I → J) : Prop where
  full (i j : I) : Function.Surjective (U.map (X := T i) (Y := T j))
  tensor (i j : I) : ∃ l, Nonempty (T i ⊗ T j ≅ T l)

namespace FullTensorFamily
variable {U : J ⥤ C} {T : I → J} (h : FullTensorFamily U T)

include h in
theorem lift {X Y : J} {i j : I} (x : T i ≅ X) (y : T j ≅ Y) (f : U.obj X ⟶ U.obj Y) :
    ∃ g : X ⟶ Y, U.map g = f := by
  obtain ⟨a,ha⟩ := h.full i j (U.map x.hom ≫ f ≫ U.map y.inv)
  refine ⟨x.inv ≫ a ≫ y.hom,?_⟩
  simp only [Functor.map_comp,ha,Category.assoc]
  exact (U.mapIso x).inv_hom_id_assoc _ |>.trans (by rw [show U.map y.inv ≫ U.map y.hom = 𝟙 _ from (U.mapIso y).inv_hom_id,Category.comp_id])

include h in
theorem map {K D : Type*} [Category* K] [MonoidalCategory K] [Category* D]
    (A : J ⥤ K) [A.Monoidal] (V : K ⥤ D) (F : C ⥤ D) [F.Full] (e : A ⋙ V ≅ U ⋙ F) :
    FullTensorFamily V (A.obj ∘ T) := by
  constructor
  · intro i j f
    obtain ⟨r,hr⟩ := F.map_surjective (X := U.obj (T i)) (Y := U.obj (T j))
      (e.inv.app (T i) ≫ f ≫ e.hom.app (T j))
    obtain ⟨g,rfl⟩ := h.full i j r
    refine ⟨A.map g,?_⟩
    apply (cancel_mono (e.hom.app (T j))).mp
    have q := e.hom.naturality g
    rw [Functor.comp_map,Functor.comp_map,hr,Iso.hom_inv_id_app_assoc] at q
    exact q
  · intro i j
    obtain ⟨l,⟨w⟩⟩ := h.tensor i j
    exact ⟨l,⟨μIso A _ _ ≪≫ A.mapIso w⟩⟩

end FullTensorFamily

variable [MonoidalCategory C]

theorem FullTensorFamily.central_map {T : I → Center C}
    (h : FullTensorFamily (Center.forget C) T)
    {D : Type*} [Category* D] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] [F.IsEquivalence] :
    FullTensorFamily (Center.forget D) ((FusionCenter.mapEquivalence F).obj ∘ T) :=
  h.map (FusionCenter.mapEquivalence F) (Center.forget D) F (Iso.refl _)

namespace BimoduleFunctor
local notation "B" => BimoduleFunctor C C C C

/-- Evaluation at the tensor unit identifies the carrier of a central object. -/
def centerEvaluation (C : Type*) [Category* C] [MonoidalCategory C] :
    (regularCenterEquivalence C).inverse ⋙ Center.forget C ≅ evaluateUnit C :=
  Functor.isoWhiskerLeft _ (regularCenterForgetIso C).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (regularCenterEquivalence C).counitIso _ ≪≫ Functor.leftUnitor _

/-- A family closed under functional composition with full evaluation
determines a full tensor family of central objects. -/
theorem fullTensorFamily (T : I → B)
    (full : ∀ (i j : I) (f : (T i).toFunctor.obj (𝟙_ C) ⟶ (T j).toFunctor.obj (𝟙_ C)),
      ∃ g : T i ⟶ T j, g.hom.app (𝟙_ C) = f)
    (mul : ∀ i j, ∃ l, Nonempty ((T j).comp (T i) ≅ T l)) :
    FullTensorFamily (Center.forget C)
      ((regularCenterEquivalence C).inverse.obj ∘ fun i => mop (T i)) := by
  have h : FullTensorFamily (evaluateUnit C) (fun i => mop (T i)) := by
    constructor
    · intro i j f
      obtain ⟨g,hg⟩ := full i j f
      exact ⟨g.mop,hg⟩
    · intro i j
      obtain ⟨l,⟨e⟩⟩ := mul i j
      exact ⟨l,⟨(mopFunctor B).mapIso e⟩⟩
  exact h.map _ _ (𝟭 C) (centerEvaluation C ≪≫ (Functor.rightUnitor _).symm)

end BimoduleFunctor
end CatLib
