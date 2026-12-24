/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 15:14:01 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.TraceQuotient
public import CatLib.CategoryTheory.Monoidal.Quotient

/-! # Descending linear and monoidal functors through trace radicals

A linear functor killing the radical factors through the actual trace
quotient. For a tensor-stable radical, its tensorator and unit descend
without making auxiliary choices of representatives.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

section Monoidal
variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    (r : HomRel C) [Congruence r] [TensorStable r] (F : C ⥤ D) [F.Monoidal]
    (h : ∀ (x y : C) (f g : x ⟶ y), r f g → F.map f = F.map g)

instance TensorStable.liftMonoidal : (CategoryTheory.Quotient.lift r F h).Monoidal :=
  let m := Functor.CoreMonoidal.ofLaxMonoidal F
  Functor.CoreMonoidal.toMonoidal {
    εIso := m.εIso
    μIso X Y := m.μIso X.as Y.as
    μIso_hom_natural_left := by
      rintro _ _ ⟨f⟩ X
      exact m.μIso_hom_natural_left f X.as
    μIso_hom_natural_right := by
      rintro _ _ X ⟨f⟩
      exact m.μIso_hom_natural_right X.as f
    associativity X Y Z := m.associativity X.as Y.as Z.as
    left_unitality X := m.left_unitality X.as
    right_unitality X := m.right_unitality X.as }

end Monoidal

namespace CyclicTrace
variable {k C D V W : Type*} [Field k] [Category* C] [Category* D] [Preadditive C]
    [Linear k C] [Preadditive D] [Linear k D] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (t : CyclicTrace k C V)

theorem relation_iff_sub {X Y : C} (f g : X ⟶ Y) :
    t.relation f g ↔ f - g ∈ t.radical X Y := by
  change (∀ a, t.tr X (f ≫ a) = t.tr X (g ≫ a)) ↔ ∀ a, t.tr X ((f - g) ≫ a) = 0
  simp only [Preadditive.sub_comp, map_sub, sub_eq_zero]

variable (F : C ⥤ D) [F.Additive]
    (h : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), f ∈ t.radical X Y → F.map f = 0)

/-- The functor induced by a radical-annihilating functor. -/
def lift : t.Quot ⥤ D :=
  CategoryTheory.Quotient.lift _ F fun _ _ f g e => by
    have u := h _ ((t.relation_iff_sub f g).mp e)
    rwa [F.map_sub, sub_eq_zero] at u

omit [Linear k D] in
@[simp] theorem lift_map {X Y : C} (f : X ⟶ Y) :
    (t.lift F h).map (t.project.map f) = F.map f := rfl

instance : (t.lift F h).Additive where
  map_add := by rintro _ _ ⟨f⟩ ⟨g⟩; exact F.map_add

instance [F.Linear k] : (t.lift F h).Linear k where
  map_smul := by rintro _ _ ⟨f⟩ a; exact F.map_smul a f

instance [MonoidalCategory C] [MonoidalCategory D] [TensorStable t.relation] [F.Monoidal] :
    (t.lift F h).Monoidal := by unfold lift; infer_instance

variable (s : CyclicTrace k D W)
    (hs : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), f ∈ t.radical X Y → F.map f ∈ s.radical _ _)

/-- Send morphism classes to the classes of their images. -/
abbrev descendFunctor : t.Quot ⥤ s.Quot :=
  t.lift (F ⋙ s.project) fun _ _ f hf => (s.map_zero_iff _).mpr (hs f hf)

@[simp] theorem descendFunctor_map {X Y : C} (f : X ⟶ Y) :
    (t.descendFunctor F s hs).map (t.project.map f) = s.project.map (F.map f) := rfl

end CyclicTrace
end CatLib
