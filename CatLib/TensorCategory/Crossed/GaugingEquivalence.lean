/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:18:46 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.CrossedEquivalence
public import CatLib.TensorCategory.Crossed.RepresentationEmbedding
public import CatLib.TensorCategory.Equivariantization.RepSquare
public import CatLib.TensorCategory.Equivariantization.TensorComparisons

/-! # Gauging an equivalence of braided crossed categories

The induced equivalence on equivariantizations is braided, and its
comparison on the distinguished copies of Rep(G) is monoidal.
-/

@[expose] public section
noncomputable section
namespace CatLib.CrossedBraiding

open CategoryTheory MonoidalCategory Limits CategoricalGroupAction EquivariantObject
open Functor.LaxMonoidal
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

universe u
section
variable {k : Type u} {G : Type*} {C D : Type*} [Field k] [IsAlgClosed k] [Group G]
    [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
    [CategoricalGroupAction G C] [TensorGroupAction k G C]
    {γ : FusionGrading k C G} {B : CrossedBraiding γ}
    [Category* D] [FusionCategory k D] [Fintype (SimpleClass D)]
    [CategoricalGroupAction G D] [TensorGroupAction k G D]
    {τ : FusionGrading k D G} {A : CrossedBraiding τ}


namespace CrossedFunctor
variable (e : CrossedFunctor B A)

local notation "L" => e.toFunctor
local notation "J" => e.toModuleFunctor
local notation "H" => mapFunctor J
local notation "E" => EquivariantObject G C

/-- At each homogeneous input, transport of a crossing with an object
carrying an equivariant structure uses the given lineator. -/
theorem exchange_homogeneous {X : C} {g : G} (hx : γ.component k C g X) (Y : E) :
    μ (L) X Y.obj ≫ (L).map (B.exchange X Y).hom =
      (A.exchange ((L).obj X) (mapObject J Y)).hom ≫ μ (L) Y.obj X := by
  rw [B.exchange_homogeneous hx, A.exchange_homogeneous (e.component hx), B.withIso_hom,
    A.withIso_hom, (L).map_comp, ← Category.assoc, e.cross, Category.assoc, Category.assoc,
    ← μ_natural_left, ← comp_whiskerRight_assoc, Category.assoc]
  rfl

/-- The tensorator intertwines the gauged braidings on all objects. -/
theorem preservesGauging : B.PreservesGauging A J := by
  intro X Y
  let Z := mapObject J Y
  change μ (L) X.obj Y.obj ≫ (L).map (B.exchange X.obj Y).hom =
    (A.exchange ((L).obj X.obj) Z).hom ≫ μ (L) Y.obj X.obj
  apply Semisimple.map_ext_simple ((L) ⋙ tensorRight ((L).obj Y.obj))
    (IsMultifusionCategory.semisimple (k := k) X.obj)
  intro i f
  have hi := (γ.component_simple_rep _ i).mpr rfl
  change (L).map f ▷ (L).obj Y.obj ≫ _ = (L).map f ▷ Z.obj ≫ _
  rw [μ_natural_left_assoc, ← (L).map_comp, B.exchange_left, (L).map_comp,
    ← Category.assoc, e.exchange_homogeneous hi, Category.assoc, A.exchange_left_assoc]
  change _ = _ ≫ (L).obj Y.obj ◁ (L).map f ≫ _
  rw [μ_natural_right]

/-- The induced functor is braided for its canonical monoidal structure. -/
@[instance_reducible] def gaugingBraided :
    letI := B.gauging
    letI := A.gauging
    (H).Braided := by
  letI := B.gauging
  letI := A.gauging
  exact { toMonoidal := mapFunctorMonoidal J e.lineator
          braided := fun X Y => EquivariantObject.Hom.ext (e.preservesGauging X Y) }

end CrossedFunctor
end

variable {k G : Type u} {C D : Type*} [Field k] [IsAlgClosed k] [Group G]
    [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
    [CategoricalGroupAction G C] [TensorGroupAction k G C]
    {γ : FusionGrading k C G} {B : CrossedBraiding γ}
    [Category* D] [FusionCategory k D] [Fintype (SimpleClass D)]
    [CategoricalGroupAction G D] [TensorGroupAction k G D]
    {τ : FusionGrading k D G} {A : CrossedBraiding τ}

namespace CrossedEquivalence
variable (e : CrossedEquivalence B A)
local notation "L" => e.equiv.toFunctor
local notation "J" => e.equiv.toModuleFunctor
local notation "H" => mapFunctor J
local notation "E" => EquivariantObject G C

include e in
/-- Gauging respects the marked representation category. -/
theorem exists_marked_equivalence :
    letI := B.gauging
    letI := A.gauging
    ∃ F : E ⥤ EquivariantObject G D, F.IsEquivalence ∧
      ∃ braiding : F.Braided, letI := braiding
      F.Linear k ∧ ∃ i : gaugedRep k G D ≅ gaugedRep k G C ⋙ F, i.hom.IsMonoidal := by
  let := B.gauging
  let := A.gauging
  let := e.gaugingBraided
  let : (L).Additive := Functor.additive_of_preserves_binary_products (L)
  exact ⟨H, (mapEquivalence e.equiv).isEquivalence_functor, e.gaugingBraided, inferInstance,
    RegularRep.comparison J k e.lineator, RegularRep.comparison_monoidal J k e.lineator⟩

end CrossedEquivalence
end CatLib.CrossedBraiding
