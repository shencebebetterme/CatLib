/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:59:55 +08:00
-/
module

public import CatLib.TwoCategory.Local.Simple
public import CatLib.TwoCategory.Local.TwoVect.Comparison
public import CatLib.TwoCategory.Generator
public import CatLib.TwoCategory.Resolution

/-! # Joint detection of holonomy by product projections

Apply the universal property of a bicategorical product with source
the regular module. Evaluation at the unit proves that the underlying
projection functors are jointly fully faithful. This permits reconstruction
of a module braiding without a specific model of the direct sum.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.TwoVect.BraidedModCat
open CategoryTheory Bicategory MonoidalCategory MonoidalLeftAction
open Functor.LaxLeftLinear
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
universe v u w t
open CategoryTheory.Functor.LeftLinear
open Limits
variable {k : Type w} [Field k] {C : Type u} [Category.{v} C]
  [MultifusionCategory k C] [BraidedCategory C] {ι : Type*}
  {D : ι → BraidedModCat.{v,u} k C} {P : ModCat.{v,u} k C}

namespace Product
variable (p : ProductCone (fun i => (D i).base) P)

/-- The functor given by the underlying projections. -/
def projections : P.carrier ⥤ ∀ i, (D i).base.carrier :=
  CategoryTheory.Functor.pi' fun i => (p.π i).obj.toFunctor

/-- Full faithfulness follows by testing the product on the regular object. -/
def jointlyFull : (projections p).FullyFaithful := by
  let e := ModCat.regularHom P
  let H := e.functor ⋙ projections p
  let : H.Faithful := by
    constructor
    intro X Y f g eq
    apply p.hom_ext
    intro i
    exact (ModCat.regularHom (D i).base).functor.map_injective (congrFun eq i)
  let : H.Full := by
    constructor
    intro X Y f
    let L (i : ι) := (ModCat.regularHom (D i).base).functor
    let w (i : ι) := (L i).preimage (X := X ≫ p.π i) (Y := Y ≫ p.π i) (f i)
    obtain ⟨a,ha,_⟩ := p.existsUnique_cell (f := X) (g := Y) w
    refine ⟨a, funext fun i => ?_⟩
    change (L i).map (a ▷ p.π i) = f i
    rw [ha]
    exact (L i).map_preimage _
  let j : e.inverse ⋙ H ≅ projections p :=
    (CategoryTheory.Functor.associator _ _ _).symm ≪≫
    CategoryTheory.Functor.isoWhiskerRight e.counitIso (projections p) ≪≫
    (projections p).leftUnitor
  exact (CategoryTheory.Functor.FullyFaithful.ofFullyFaithful (e.inverse ⋙ H)).ofIso j


/-- Transport each component by its projection lineator. -/
def coordinate (i : ι) :
    actionPairs C P.carrier ⋙ (p.π i).obj.toFunctor ≅
    actionPairs C P.carrier ⋙ (p.π i).obj.toFunctor :=
  let F := (p.π i).obj.toFunctor
  (ActionIso.pairLineator C F).symm ≪≫
    CategoryTheory.Functor.isoWhiskerLeft ((𝟭 C).prod F) (D i).braiding.val ≪≫
    ActionIso.pairLineator C F

/-- Reassemble the holonomies using joint full faithfulness. -/
def holonomy : ActionIso C P.carrier :=
  ((jointlyFull p).whiskeringRight (C × P.carrier)).preimageIso {
    hom := {
      app x i := (coordinate p i).hom.app x
      naturality x y f := funext fun i => (coordinate p i).hom.naturality f }
    inv := {
      app x i := (coordinate p i).inv.app x
      naturality x y f := funext fun i => (coordinate p i).inv.naturality f }
    hom_inv_id := by ext x i; exact (coordinate p i).hom_inv_id_app x
    inv_hom_id := by ext x i; exact (coordinate p i).inv_hom_id_app x }

theorem projected (i : ι) (X : C) (m : P) :
    μₗ (p.π i).obj.toFunctor X m ≫ (p.π i).obj.toFunctor.map ((holonomy p).hom.app (X,m)) =
    (D i).σ X ((p.π i).obj.toFunctor.obj m) ≫ μₗ (p.π i).obj.toFunctor X m := by
  let a : (projections p).obj (X ⊙ₗ m) ⟶ (projections p).obj (X ⊙ₗ m) :=
    fun j => (coordinate p j).hom.app (X,m)
  have e := congrFun ((jointlyFull p).map_preimage a) i
  change _ ≫ (projections p).map ((jointlyFull p).preimage a) i = _
  rw [e]
  exact (μₗIso (p.π i).obj.toFunctor X m).hom_inv_id_assoc _

/-- The sum braiding satisfies both diagrams, including the empty family. -/
def total : BraidedModCat.{v,u} k C :=
  ⟨P, holonomy p, ActionIso.laws_of_jointly_faithful
    (D := fun i => (D i).base.carrier) (fun i => (p.π i).obj.toFunctor)
    (fun e => (jointlyFull p).map_injective (funext e))
    (fun i => (D i).braiding.val) (holonomy p) (projected p) (fun i => (D i).braiding.property)⟩


theorem preserves_π (i : ι) : preserves (total p) (D i) (p.π i) :=
  fun X m => (projected p i X m).symm

/-- A functor into a product is local exactly when its components are. -/
theorem preserves_iff (M : BraidedModCat.{v,u} k C) (F : M.base ⟶ P) :
    preserves M (total p) F ↔ ∀ i, preserves M (D i) (F ≫ p.π i) := by
  refine ⟨fun h i => preserves_comp h (preserves_π p i), fun h X m => ?_⟩
  apply (jointlyFull p).map_injective
  funext i
  let G := (p.π i).obj.toFunctor
  change G.map _ = G.map _
  apply (cancel_epi (μₗ G X (F.obj.toFunctor.obj m))).mp
  rw [G.map_comp, G.map_comp, ← Category.assoc, ← preserves_π p i X, Category.assoc,
    ← Category.assoc (μₗ _ _ _)]
  exact h i X m

variable [IsAlgClosed k] [CharZero k] (q : DirectSum (fun i => (D i).base) P)

/-- The diagonal is local by the unit law. Off-diagonal entries are zero. -/
theorem preserves_ι (i : ι) : preserves (D i) (total q.toProductCone) (q.ι₀ i) := by
  apply (preserves_iff q.toProductCone (D i) (q.ι₀ i)).mpr
  intro j
  by_cases e : i = j
  · subst j
    exact preserves_of_iso (q.diagonal i) (preserves_id (D i))
  · exact (preserves (D i) (D j)).prop_of_isZero (q.offDiagonal i j e)

end Product
end CatLib.TwoCategory.TwoVect.BraidedModCat
