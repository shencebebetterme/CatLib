/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 15:28:55 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.Pivotal
public import CatLib.TensorCategory.Equivariantization.TraceQuotient
public import CatLib.TensorCategory.Pivotal.KaroubianIdeal

/-! # Trace invariance under a pivotal group action

When the unit has scalar endomorphisms, a linear pivotal autoequivalence
preserves the left trace. Averaging therefore compares the actual pivotal
trace radicals before and after equivariantization.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits FusionCenter EquivariantObject CategoricalGroupAction
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable (k : Type*) [Field k] {C : Type*} [Category* C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [RightRigidCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    (p : PivotalStructure C) (unit : Function.Bijective (algebraMap k (End (𝟙_ C))))

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
include unit in
/-- A linear pivotal endofunctor acts trivially on all trace values. -/
theorem PivotalStructure.leftTrace_map {F : C ⥤ C} [F.Monoidal] [F.Linear k]
    (h : PivotalPair.Preserves F p p) {X : C} (f : X ⟶ X) :
    p.leftTrace (F.map f) = p.leftTrace f := by
  obtain ⟨a,e⟩ := unit.surjective (End.of (p.leftTrace f))
  have eq : p.leftTrace f = a • 𝟙 _ := congrArg End.asHom e.symm
  rw [h.leftTrace, eq, F.map_smul, F.map_id, Linear.smul_comp, Category.id_comp,
    Linear.comp_smul, ε_η]

variable {G : Type*} [Group G] [CategoricalGroupAction G C] [TensorGroupAction k G C]
    (hp : ∀ g : G, PivotalPair.Preserves (act C g) p p)
local notation "T" => p.cyclicTrace k
local notation "S" => PivotalStructure.cyclicTrace (equivariantPivot p hp) k

include unit hp in
theorem PivotalStructure.invariant : (T).Invariant G :=
  fun g _ f => p.leftTrace_map k unit (hp g) f

include unit hp in
theorem PivotalStructure.stable_action : ActionStable (Discrete G) (T).relation :=
  (p.invariant k unit hp).stable

variable [HasFiniteBiproducts C]

/-- The two trace tests have different codomains but the same zeros. -/
theorem EquivariantObject.trace_zero_iff (X : EquivariantObject G C) (f : X ⟶ X) :
    (S).tr X f = 0 ↔ (T).tr X.obj f.hom = 0 := by
  change (equivariantPivot p hp).leftTrace f = 0 ↔ p.leftTrace f.hom = 0
  rw [← equivariantPivot_leftTrace p hp]
  exact ⟨fun e => congrArg Hom.hom e, fun e => Hom.ext e⟩

variable [Fintype G] [NeZero (Fintype.card G : k)]

include unit in
/-- The forgetful functor preserves and reflects negligible morphisms. -/
theorem EquivariantObject.negligible_iff {X Y : EquivariantObject G C} (f : X ⟶ Y) :
    f ∈ (S).radical X Y ↔ f.hom ∈ (T).radical X.obj Y.obj :=
  (p.invariant k unit hp).equivariant_radical (S) (trace_zero_iff k p hp) f

include unit in
/-- Tensor stability transfers even if the source pivot is not spherical. -/
theorem EquivariantObject.tensorStable [TensorStable (p.cyclicTrace k).relation] :
    TensorStable (S).relation where
  left X _ _ {f g} h := by
    have e {Y Z : EquivariantObject G C} (a b : Y ⟶ Z) :=
      (p.invariant k unit hp).equivariant_relation (S) (trace_zero_iff k p hp) a b
    apply (e _ _).mpr
    change (T).relation (𝟙 X.obj ⊗ₘ f.hom) (𝟙 X.obj ⊗ₘ g.hom)
    rw [id_tensorHom, id_tensorHom]
    exact TensorStable.left X.obj ((e f g).mp h)
  right _ _ {f g} X h := by
    have e {Y Z : EquivariantObject G C} (a b : Y ⟶ Z) :=
      (p.invariant k unit hp).equivariant_relation (S) (trace_zero_iff k p hp) a b
    apply (e _ _).mpr
    change (T).relation (f.hom ⊗ₘ 𝟙 X.obj) (g.hom ⊗ₘ 𝟙 X.obj)
    rw [tensorHom_id, tensorHom_id]
    exact TensorStable.right X.obj ((e f g).mp h)

end CatLib
