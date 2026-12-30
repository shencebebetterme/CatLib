/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:45:50 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.BinaryRibbon

/-! # Left tensoring on the strict word model

The triangle identity identifies concatenation with a single letter on
the left with a whiskered right unitor. Consequently adjoints on words
commute with tensoring by any word on the left. Tensoring on the right
by an arbitrary word would also require control of the associator in
the initial presentation.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 200000

namespace Strictification

variable {C : Type*} [Category* C] [MonoidalCategory C] [DaggerCategory C]
  (t : ∀ {X Y U V : C} (f : X ⟶ Y) (g : U ⟶ V), dagger (f ⊗ₘ g) = dagger f ⊗ₘ dagger g)
  (l : ∀ X : C, IsUnitaryIso (λ_ X)) (r : ∀ X : C, IsUnitaryIso (ρ_ X))

abbrev letter (X : C) : Words C := [X]

include t r in
theorem append_singleton_unitary (X : C) (Y : Words C) : IsUnitaryIso (appendIso [X] Y) := by
  have h : appendIso [X] Y = whiskerRightIso (ρ_ X) (eval Y) :=
    Iso.ext (triangle X (eval Y))
  rw [h]
  change dagger ((ρ_ X).hom ▷ eval Y) = (ρ_ X).inv ▷ eval Y
  rw [← tensorHom_id,t,(r X).dagger_hom,DaggerCategory.dagger_id,tensorHom_id]

include t r in
theorem tensor_singleton_adj {X Y : C} {U V : Words C}
    (f : (letter X) ⟶ letter Y) (g : U ⟶ V) : dagger (f ⊗ₘ g) = dagger f ⊗ₘ dagger g :=
  word_tensor_dagger_of_unitary t (X := letter X) (Y := letter Y) (append_singleton_unitary t r X _) (append_singleton_unitary t r Y _) f g

include t l r in
theorem word_whiskerLeft_adj (X : Words C) {U V : Words C} (g : U ⟶ V) :
    dagger (X ◁ g) = X ◁ dagger g := by
  induction X with
  | nil =>
    rw [← id_tensorHom,word_tensor_dagger_of_unitary t (X := []) (Y := []) (U := U) (V := V) (l (eval U)) (l (eval V)),DaggerCategory.dagger_id,id_tensorHom]
  | cons a X ih =>
    let A := letter a
    have e (Z : Words C) : IsUnitaryIso (α_ A X Z) :=
      IsUnitaryIso.transport (C := Words C) (List.append_assoc A X Z)
    change dagger ((A ⊗ X) ◁ g) = (A ⊗ X) ◁ dagger g
    rw [tensor_whiskerLeft,tensor_whiskerLeft,DaggerCategory.dagger_comp,
      DaggerCategory.dagger_comp,(e U).dagger_hom,(e V).dagger_inv,Category.assoc,
      ← id_tensorHom A,tensor_singleton_adj t r,DaggerCategory.dagger_id,id_tensorHom,ih]

include t r in
theorem crossing_singleton_unitary [BraidedCategory C] (b : ∀ X Y : C, IsUnitaryIso (β_ X Y))
    (X Y : C) : IsUnitaryIso (β_ (letter X) (letter Y)) := by
  let e := β_ (letter X) (letter Y)
  let a := (appendIso [X] [Y]).symm ≪≫ β_ (eval [X]) (eval [Y]) ≪≫ appendIso [Y] [X]
  have u : IsUnitaryIso a := (append_singleton_unitary t r X [Y]).symm.trans
    ((b _ _).trans (append_singleton_unitary t r Y [X]))
  apply (cancel_epi e.hom).mp
  change e.hom ≫ dagger e.hom = e.hom ≫ e.inv
  rw [e.hom_inv_id]
  apply (evaluation C).map_injective
  change (evaluation C).map e.hom ≫ dagger ((evaluation C).map e.hom) = 𝟙 _
  rw [show (evaluation C).map e.hom = a.hom from evaluation_braiding [X] [Y],
    u.dagger_hom,Iso.hom_inv_id]

end Strictification

open Strictification

universe u v
variable {C : Type u} [Category.{v} C] [BraidedFusionCategory ℂ C] {r : RibbonStructure C}

/-- A strict ribbon model with positive forms. Every left tensor functor
preserves the adjoints. On the chosen representatives of all objects,
the crossings are unitary and the first arrow can vary as well. -/
def RibbonStructure.HasStrictLeftDagger (r : RibbonStructure C) : Prop :=
  ∃ (D : Type (max u v)) (_ : Category.{v} D) (_ : FusionCategory ℂ D) (βd : BraidedCategory D)
    (_ : CStarCategory D) (_ : Bicategory.Strict (MonoidalSingleObj D))
    (F : D ⥤ C) (_ : F.Braided) (s : RibbonStructure D) (g : C → D),
    F.IsEquivalence ∧ F.Additive ∧ F.Linear ℂ ∧
    TensorCategory.PreservesTwist F s.θ r.θ ∧
    (s.IsModular ℂ ↔ r.IsModular ℂ) ∧
    (∀ X, Nonempty (F.obj (g X) ≅ X)) ∧
    (∀ X Y : C, IsUnitaryIso (βd.braiding (g X) (g Y))) ∧
    (∀ {X Y : C} {U V : D} (f : g X ⟶ g Y) (h : U ⟶ V),
      dagger (f ⊗ₘ h) = dagger f ⊗ₘ dagger h) ∧
    (∀ X : D, ∀ {U V : D} (h : U ⟶ V), dagger (X ◁ h) = X ◁ dagger h) ∧
    (∀ X, IsUnitaryIso (s.θ.app X)) ∧
    r.toBraidingTwist.toPivotal.PositivePairing F

attribute [local instance] Strictification.evalAdditive Strictification.evalLinear

theorem FusionCenter.PositiveRibbon.hasStrictLeftDagger (p : PositiveRibbon r) :
    r.HasStrictLeftDagger := by
  obtain ⟨P,d,b,be,_,_,_,_,t,h,l,q,_,_⟩ := p.hasBinaryDagger
  let j (X : C) := P.tag X (P.choose X)
  let : (Strictification.evaluation P.Obj).IsEquivalence := {}
  let F := Strictification.evaluation P.Obj ⋙ P.eval
  let A := FusionCategory.ofMonoidalEquivalence ℂ (strictMonoidalEquivalence P.Obj)
  let : RigidCategory (Words P.Obj) := A.rigid
  let B := BraidedFusionCategory.ofExisting ℂ (Words P.Obj)
  let c : CStarCategory (Words P.Obj) := CStarCategory.ofFullyFaithful (fullyFaithfulInducedFunctor _)
  let s := r.pullback F
  have u : TensorCategory.PreservesTwist F s.θ r.θ := r.map_pullback F
  exact ⟨Words P.Obj,inferInstance,A,wordBraiding,c,wordStrict,F,inferInstance,s,fun X => letter (j X),
    inferInstance,inferInstance,inferInstance,u,TensorCategory.isModular_iff_of_preservesTwist ℂ _ u,
    fun X => ⟨P.eval.mapIso (ρ_ (j X))⟩,
    fun X Y => crossing_singleton_unitary t q h (j X) (j Y),
    fun f g => tensor_singleton_adj t q f g,word_whiskerLeft_adj t l q,s.twist_unitary,
    RibbonStructure.positivePairing_map p F u⟩

end CatLib
