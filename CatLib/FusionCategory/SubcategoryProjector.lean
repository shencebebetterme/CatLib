/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 19:50:27 +08:00
-/
module

public import CatLib.FusionCategory.ClosedSimpleClasses
public import CatLib.CategoryTheory.Semisimple.SupportIdempotent
public import CatLib.FusionCategory.Center.CentralEnd

/-! # The projector onto a collection of simple summands

In a split fusion category, a set of simple classes defines a natural
idempotent on the identity functor. For a fusion subcategory this idempotent
commutes with left tensoring by each of its objects.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory CatLib.FusionCenter
open scoped Classical
namespace CatLib
variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
set_option backward.isDefEq.respectTransparency false

/-- Projection onto all isotypic components in a specified set of simple classes. -/
def simpleSupportProjector (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] (P : SimpleClass C → Prop) : 𝟭 C ⟶ 𝟭 C :=
  Semisimple.supportProjector P (fun X => IsMultifusionCategory.semisimple (k := k) X)

theorem simpleSupportProjector_rep (P : SimpleClass C → Prop) (i : SimpleClass C) :
    (simpleSupportProjector k P).app i.rep = if P i then 𝟙 _ else 0 :=
  Semisimple.supportProjector_rep _ _ i

/-- Projecting a map from a simple either fixes or annihilates it. -/
theorem comp_simpleSupportProjector (P : SimpleClass C → Prop) {X : C} (i : SimpleClass C)
    (f : i.rep ⟶ X) : f ≫ (simpleSupportProjector k P).app X = if P i then f else 0 :=
  Semisimple.comp_supportProjector _ _ i f

theorem simpleSupportProjector_idempotent (P : SimpleClass C → Prop) :
    simpleSupportProjector k P ≫ simpleSupportProjector k P = simpleSupportProjector k P :=
  Semisimple.supportProjector_idempotent _ _

theorem simpleSupportProjector_eq_id_iff (P : SimpleClass C → Prop) (X : C) :
    (simpleSupportProjector k P).app X = 𝟙 X ↔ simpleSupport P X :=
  Semisimple.supportProjector_eq_id_iff _ _ _

theorem simpleSupportProjector_map_iff {l : Type*} [Field l] [IsAlgClosed l]
    {D : Type*} [Category* D] [FusionCategory l D]
    (P : SimpleClass C → Prop) (Q : SimpleClass D → Prop) (F : C ⥤ D) [F.Additive] :
    (∀ X, (simpleSupportProjector l Q).app (F.obj X) = F.map ((simpleSupportProjector k P).app X)) ↔
      ∀ (i : SimpleClass C) (j : SimpleClass D), (∃ f : j.rep ⟶ F.obj i.rep, f ≠ 0) →
        (P i ↔ Q j) :=
  Semisimple.map_supportProjector_iff _ _ _ _ F

namespace ClosedSimpleClasses
variable (S : ClosedSimpleClasses k C)

/-- The supported objects are exactly the objects fixed by the support projector. -/
theorem supportProjector_eq_id_iff (X : C) :
    (simpleSupportProjector k S.mem).app X = 𝟙 X ↔ S.property X :=
  simpleSupportProjector_eq_id_iff S.mem X

/-- An adjoint pair respects the support projection exactly when both functors
preserve the corresponding supported subcategories. -/
theorem supportProjector_map_iff {D : Type*} [Category* D] [FusionCategory k D]
    (T : ClosedSimpleClasses k D) {F : C ⥤ D} [F.Additive] {G : D ⥤ C} (a : F ⊣ G) :
    (∀ X, (simpleSupportProjector k T.mem).app (F.obj X) =
      F.map ((simpleSupportProjector k S.mem).app X)) ↔
      (∀ X, S.property X → T.property (F.obj X)) ∧ (∀ Y, T.property Y → S.property (G.obj Y)) :=
  Semisimple.map_supportProjector_iff_of_adjunction _ S.mem _ T.mem F a

/-- Left tensoring by a supported object preserves both the supported and the
complementary simple summands. -/
theorem supportProjector_tensor_left {U : C} (hU : S.property U) (X : C) :
    (simpleSupportProjector k S.mem).app (U ⊗ X) = U ◁ (simpleSupportProjector k S.mem).app X :=
  (S.supportProjector_map_iff S (tensorLeftAdjunction (ᘁU : C) U)).mpr
    ⟨fun _ h => ObjectProperty.prop_tensor hU h,
      fun _ h => ObjectProperty.prop_tensor (S.leftDual_mem hU) h⟩ X

end ClosedSimpleClasses
end CatLib
