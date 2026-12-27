/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:00:12 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.TranslationCoherence
public import CatLib.TensorCategory.Crossed.CrossedEquivalence
public import CatLib.TensorCategory.Module.InternalHomModuleFunctor

/-! # Upgrading a graded equivalence to a crossed equivalence

For faithful gradings, equivariance and compatibility with all crossings
can be reconstructed from preservation of the neutral half-braidings.
-/

@[expose] public section
noncomputable section
namespace CatLib.CrossedBraiding
open CategoryTheory MonoidalCategory CategoricalGroupAction
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {k G C D : Type*} [Field k] [IsAlgClosed k] [Group G]
    [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
    [CategoricalGroupAction G C] [TensorGroupAction k G C]
    {γ : FusionGrading k C G} (B : CrossedBraiding γ)
    [Category* D] [FusionCategory k D] [Fintype (SimpleClass D)]
    [CategoricalGroupAction G D] [TensorGroupAction k G D]
    {τ : FusionGrading k D G} (A : CrossedBraiding τ)
    (e : γ.GradedEquivalence τ)
local notation "F" => e.equiv.functor
local notation "T" a:max => act C a
local notation "S" a:max => act D a
open MonoidalLeftAction Functor.LaxLeftLinear
open scoped MonoidalLeftAction

namespace PreservesNeutral
variable {B A e} (p : B.PreservesNeutral A e) (hf : γ.IsFaithful) (ht : τ.IsFaithful)

/-- The reconstructed translations give a functor of module categories. -/
@[instance_reducible] def leftLinear : (F).LeftLinear (Discrete G) := by
  letI : (F).LaxLeftLinear (Discrete G) := {
    μₗ g X := (p.translation hf ht g.as).hom.app X
    μₗ_naturality_left := by
      rintro ⟨g⟩ ⟨h⟩ f X
      obtain rfl : g = h := Discrete.eq_of_hom f
      erw [Subsingleton.elim f (𝟙 _),id_actionHomLeft,id_actionHomLeft,
        CategoryTheory.Functor.map_id,Category.comp_id,Category.id_comp]
    μₗ_naturality_right := fun g _ _ f => (p.translation hf ht g.as).hom.naturality f
    μₗ_associativity := fun g h X => p.translation_mul hf ht g.as h.as X
    μₗ_unitality := p.translation_one hf ht }
  letI (g : Discrete G) (X : C) : IsIso (μₗ (F) g X) :=
    inferInstanceAs (IsIso ((p.translation hf ht g.as).hom.app X))
  exact ModuleInternalHom.leftLinearOfIsIso (C := Discrete G) (F)

/-- Lift the given equivalence, retaining its functor and tensorators. -/
def upgrade : CrossedEquivalence B A where
  toFunctor := F
  linear := p.leftLinear hf ht
  lineator g := p.translation_monoidal hf ht g
  component m := e.preserves _ _ m
  cross {M g} m X := by
    apply (cancel_mono (δ F ((T g).obj X) M)).mp
    simp only [Category.assoc,μ_δ]
    erw [Category.comp_id]
    exact (p.translation_app hf ht g X m).symm

end PreservesNeutral

namespace CrossedEquivalence
variable {B A} (J : CrossedEquivalence B A)

/-- Forget the lineator of a crossed equivalence. -/
def toGraded : γ.GradedEquivalence τ where
  equiv := J.toFunctor.asEquivalence
  additive := J.additive
  linear := J.kLinear
  monoidal := J.monoidal
  preserves _ _ := J.component

theorem preservesNeutral : B.PreservesNeutral A J.toGraded := by
  intro M m X
  rw [neutralIso,neutralIso,withIso_hom,withIso_hom,mapPair_post]
  have q : mapPair J.toFunctor (B.cross m X).hom =
      A.withMap (J.component m) ((lineatorIso J.toFunctor (1 : G)).hom.app X) := by
    rw [mapPair,← Category.assoc,J.cross]
    simp only [Category.assoc,μ_δ,withMap]
    erw [Category.comp_id]
  change mapPair J.toFunctor (B.cross m X).hom ≫
    J.toFunctor.map ((oneIso G C).hom.app X) ▷ J.toFunctor.obj M =
      A.withMap (J.component m) ((oneIso G D).hom.app (J.toFunctor.obj X))
  rw [q,A.withMap_comp]
  exact congrArg (A.withMap (J.component m) (Y := J.toFunctor.obj X) (Z := J.toFunctor.obj X))
    (μₗ_unitality (C := Discrete G) J.toFunctor X).symm

end CrossedEquivalence
end CatLib.CrossedBraiding
