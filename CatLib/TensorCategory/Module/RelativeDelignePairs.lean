/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:36:20 +08:00
-/
module

public import CatLib.TensorCategory.Module.BalancedPairs
public import CatLib.CategoryTheory.Linear.RetractExtension
public import CatLib.CategoryTheory.Abelian.DeligneSemisimple

/-! # A retract criterion for the relative Deligne product

Let `B : M × N ⥤ P` be balanced, with every object of `P` a retract of
some `B(m,n)` and all objects of `P` projective. To prove the relative
universal property one can work with just the objects `B(m,n)` and all
arrows between them. Extension to arbitrary retracts is automatic. In
particular a calculus of arrows between pairs need only give compatible
maps on Hom spaces and naturality for these arrows.
-/

@[expose] public section
noncomputable section
namespace CatLib.RelativeDeligneTensorProduct
open CategoryTheory MonoidalCategory Limits
set_option backward.isDefEq.respectTransparency false
universe v u
variable {k : Type*} [Field k] {C M N P : Type*} [Category* C] [Category* M] [Category* N]
  [Category* P] [MonoidalCategory C] [MonoidalRightAction C M] [MonoidalLeftAction C N]
  [Abelian M] [Abelian N] [Abelian P] [Linear k M] [Linear k N] [Linear k P]
  [∀ X : P, Projective X] (B : RightExactBalancedFunctor C M N P k)
  (dense : ∀ W, ∃ p : M × N, Nonempty (Retract W (B.obj.toFunctor.obj p)))

include dense in
/-- Verify balanced extension and fullness only on the full subcategory of
pairs. Every additive extension from it to `P` is automatically exact. -/
def ofPairs
    (lift : ∀ (D : Type u) [Category.{v} D] [Abelian D] [Linear k D]
      (H : RightExactBalancedFunctor C M N D k), ∃ F : B.obj.Pairs ⥤ D,
        F.Additive ∧ F.Linear k ∧ Nonempty (B.obj.pairs.postcompose F ≅ H.obj))
    (natural : ∀ (D : Type u) [Category.{v} D] [Abelian D] [Linear k D]
      (F G : RightExactLinearFunctor k P D) (α : B.obj.postcompose F.obj ⟶ B.obj.postcompose G.obj),
        ∃ β : B.obj.inclusion ⋙ F.obj ⟶ B.obj.inclusion ⋙ G.obj,
          ∀ x : M × N, β.app x = α.hom.app x) :
    RelativeDeligneTensorProduct.{v,u} (C := C) (M := M) (N := N) (P := P) k where
  tensor := B
  universal D _ _ _ := by
    let J := B.obj.inclusion
    let ff := fullyFaithfulInducedFunctor B.obj.toFunctor.obj
    have d : ∀ W, ∃ p, Nonempty (Retract W (J.obj p)) := dense
    refine { faithful := ⟨?_⟩, full := ⟨?_⟩, essSurj := ⟨?_⟩ }
    · intro F G α β eq
      apply ObjectProperty.hom_ext
      apply RetractExtension.hom_ext J d
      intro x
      have h : (B.obj.restrict D).map α.hom = (B.obj.restrict D).map β.hom :=
        congrArg ((rightExactBalanced C M N D k).ι.map) eq
      exact NatTrans.congr_app (congrArg BalancedBifunctor.Hom.hom h) x
    · intro F G α
      obtain ⟨β,h⟩ := natural D F G α.hom
      let γ := RetractExtension.extendNat J ff d β
      refine ⟨ObjectProperty.homMk γ, ObjectProperty.hom_ext _ (BalancedBifunctor.Hom.ext ?_)⟩
      ext x
      exact (RetractExtension.extendNat_app J ff d β x).trans (h x)
    · intro H
      obtain ⟨F,add,lin,⟨e⟩⟩ := lift D H
      let G := RetractExtension.extend J ff d F
      let R : RightExactLinearFunctor k P D :=
        ⟨G, (exact_of_all_projective G).2, inferInstanceAs (G.Linear k)⟩
      let c := (B.obj.pairs.restrict D).mapIso (RetractExtension.iso J ff d F)
      exact ⟨R,⟨ObjectProperty.isoMk _ (c ≪≫ e)⟩⟩

include dense in
/-- A concrete version of `ofPairs`. Supply the linear action on all
pair-to-pair arrows and the naturality equation for balanced transformations.
No choices of splittings or right-exact extensions occur in these inputs. -/
def ofPairMaps
    (lift : ∀ (D : Type u) [Category.{v} D] [Abelian D] [Linear k D]
      (H : RightExactBalancedFunctor C M N D k), Nonempty (BalancedBifunctor.PairMaps k B.obj H.obj))
    (natural : ∀ (D : Type u) [Category.{v} D] [Abelian D] [Linear k D]
      (F G : RightExactLinearFunctor k P D) (α : B.obj.postcompose F.obj ⟶ B.obj.postcompose G.obj)
      {x y : M × N} (f : B.obj.toFunctor.obj x ⟶ B.obj.toFunctor.obj y),
        F.obj.map f ≫ α.hom.app y = α.hom.app x ≫ G.obj.map f) :
    RelativeDeligneTensorProduct.{v,u} (C := C) (M := M) (N := N) (P := P) k :=
  ofPairs B dense (fun D _ _ _ H => by
    obtain ⟨w⟩ := lift D H
    exact ⟨w.toFunctor, inferInstance, inferInstance, ⟨w.iso⟩⟩) (fun D _ _ _ F G α =>
      ⟨{ app := fun x => α.hom.app x
         naturality := fun _ _ f => natural D F G α f.hom }, fun _ => rfl⟩)

end CatLib.RelativeDeligneTensorProduct
