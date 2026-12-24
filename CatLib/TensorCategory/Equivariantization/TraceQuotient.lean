/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 15:22:54 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.TraceDescent
public import CatLib.TensorCategory.Equivariantization.InvariantTrace

/-! # Equivariant morphisms in trace quotients

Averaging an arbitrary lift of a projected intertwiner proves fullness.
Comparing the two radicals then proves faithfulness of the functor out
of the quotient of equivariant objects (Etingof–Ostrik 3.15).
-/

@[expose] public section
noncomputable section
namespace CatLib.CyclicTrace
open CategoryTheory Limits CategoricalGroupAction EquivariantObject
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
attribute [local instance] ActionStable.quotientAction
variable {k C V : Type*} [Field k] [Category* C] [Preadditive C] [Linear k C]
    [AddCommGroup V] [Module k V] (t : CyclicTrace k C V)
    (G : Type*) [Group G] [CategoricalGroupAction G C] [ActionStable (Discrete G) t.relation]
local notation "E" => projectFunctor G t.relation

variable [HasFiniteBiproducts C]

instance projectFunctor_additive : (E).Additive where
  map_add := Hom.ext rfl

variable [∀ g : G, (act C g).Linear k]

instance quotient_act_linear (g : G) : (act t.Quot g).Linear k where
  map_smul := by
    rintro _ _ ⟨f⟩ a
    exact congrArg t.project.map ((act C g).map_smul a f)

instance projectFunctor_linear : (E).Linear k where
  map_smul := by intros; exact Hom.ext rfl

omit [HasFiniteBiproducts C] [∀ g : G, (act C g).Linear k] in
/-- On underlying maps, projection commutes with conjugation. -/
theorem project_translate (g : G) (X Y : EquivariantObject G C) (a : X.obj ⟶ Y.obj) :
    t.project.map (translate g X Y a) = translate g ((E).obj X) ((E).obj Y) (t.project.map a) :=
  rfl

variable [Fintype G] [NeZero (Fintype.card G : k)]

/-- Every intertwiner between projected objects lifts to an intertwiner.
The source and target need not be semisimple. -/
instance projectFunctor_full : (E).Full where
  map_surjective {X Y} f := by
    obtain ⟨a,e⟩ := t.project.map_surjective (X := X.obj) (Y := Y.obj) f.hom
    refine ⟨average G C (fun _ _ => division k _ _) X Y a, Hom.ext ?_⟩
    apply (division k (Fintype.card G) _).injective
    change Fintype.card G • t.project.map (average G C _ X Y a).hom = Fintype.card G • f.hom
    rw [← t.project.map_nsmul, average_order, t.project.map_sum]
    simp only [t.project_translate G, e, translate_hom, Finset.sum_const, Finset.card_univ]

variable {t G} (h : t.Invariant G)
variable {W : Type*} [AddCommGroup W] [Module k W]
    (s : CyclicTrace k (EquivariantObject G C) W)
    (he : ∀ (X : EquivariantObject G C) (f : X ⟶ X), s.tr X f = 0 ↔ t.tr X.obj f.hom = 0)
include h he

omit [ActionStable (Discrete G) t.relation] in
/-- The trace used on the equivariantization may have a different codomain.
For example, the unit endomorphisms upstairs are intertwiners. -/
theorem Invariant.equivariant_radical {X Y : EquivariantObject G C} (f : X ⟶ Y) :
    f ∈ s.radical X Y ↔ f.hom ∈ t.radical X.obj Y.obj := by
  rw [← h.mem_radical_iff f]
  exact forall_congr' fun g => he X (f ≫ g)

omit [ActionStable (Discrete G) t.relation] in
theorem Invariant.equivariant_relation {X Y : EquivariantObject G C} (f g : X ⟶ Y) :
    s.relation f g ↔ t.relation f.hom g.hom := by
  rw [s.relation_iff_sub, t.relation_iff_sub, h.equivariant_radical s he]
  rfl

/-- The equivariant projection has kernel exactly the negligible ideal
for the trace obtained by forgetting equivariance. -/
theorem Invariant.project_zero_iff {X Y : EquivariantObject G C} (f : X ⟶ Y) :
    (E).map f = 0 ↔ f ∈ s.radical _ _ := by
  rw [h.equivariant_radical s he, ← t.map_zero_iff]
  exact ⟨fun e => congrArg Hom.hom e, fun e => Hom.ext e⟩

/-- The comparison from the semisimplification of equivariant objects
to equivariant objects of the semisimplification. -/
abbrev Invariant.comparison : s.Quot ⥤ EquivariantObject G t.Quot :=
  s.lift (E) (fun _ _ f => (h.project_zero_iff s he f).mpr)

instance Invariant.comparison_full : (h.comparison s he).Full where
  map_surjective {X Y} f := by
    obtain ⟨g,e⟩ := (E).map_surjective (X := X.as) (Y := Y.as) f
    exact ⟨s.project.map g,e⟩

instance Invariant.comparison_faithful : (h.comparison s he).Faithful where
  map_injective := by
    rintro X Y ⟨f⟩ ⟨g⟩ e
    apply CategoryTheory.Quotient.sound
    rw [s.relation_iff_sub, ← h.project_zero_iff s he, (E).map_sub, sub_eq_zero]
    exact e

end CatLib.CyclicTrace
