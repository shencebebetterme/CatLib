/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:07:01 +08:00
-/
module

public import CatLib.CategoryTheory.RetractFamily.NatTrans
public import CatLib.TensorCategory.Equivariantization.Induction
public import CatLib.TensorCategory.Equivariantization.RepNaturalityExtension

/-! # Descent for monoidal equivariant transformations

The forgetful functor generates the original category by retracts, via
the unit summand of induction. The extension of a transformation over
Rep(G) is forced on those generators. The translation lineator and the
tensorator tests therefore reduce to the equivariant objects themselves.

See quantum-topology R670 (4934c65).
-/

@[expose] public section
noncomputable section
namespace CatLib.EquivariantObject
open CategoryTheory MonoidalCategory Limits CategoricalGroupAction
open Functor.LaxMonoidal Functor.LaxLeftLinear
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

/-- Each object is a retract of the underlying object of its induction. -/
theorem forget_generates (G C : Type*) [Group G] [Finite G] [Category* C] [Abelian C]
    [CategoricalGroupAction G C] [∀ g : G, (act C g).Additive] :
    RetractPres.Generates (forget G C).obj := by
  intro X
  refine ⟨1, fun _ => induced G X, ⟨fun _ => inductionι G X, fun _ => inductionπ G X, ?_⟩⟩
  simp

section
variable {G : Type*} [Group G] [Finite G]
    {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [CategoricalGroupAction G C] [∀ g : G, (act C g).Additive]
    [Preadditive D] [CategoricalGroupAction G D] [∀ g : G, (act D g).Additive]
    (F H : ModuleFunctor (Discrete G) C D) [F.toFunctor.Additive]

local notation "E" => EquivariantObject G C
local notation "T" => F.toFunctor
local notation "S" => H.toFunctor

/-- A transformation on the original category giving equivariant components
is already compatible with both translation lineators. -/
theorem module_of_components (a : mapFunctor F ⟶ mapFunctor H)
    (b : (T) ⟶ (S)) (e : ∀ X : E, b.app X.obj = (a.app X).hom) :
    IsModuleNatTrans (Discrete G) b := by
  rintro ⟨g⟩ X
  have h : (lineatorIso (T) g).hom ≫ Functor.whiskerLeft (act C g) b =
      Functor.whiskerRight b (act D g) ≫ (lineatorIso (S) g).hom := by
    apply (forget_generates G C).natTrans_ext
    intro Z
    change μₗ (T) (Discrete.mk g) Z.obj ≫ b.app ((act C g).obj Z.obj) =
      (act D g).map (b.app Z.obj) ≫ μₗ (S) (Discrete.mk g) Z.obj
    apply (cancel_mono ((S).map (Z.u g).hom)).mp
    rw [Category.assoc, ← b.naturality, e, ← Category.assoc, Category.assoc _ (μₗ _ _ _)]
    exact (a.app Z).comm g
  exact NatTrans.congr_app h X

end

universe u
section
variable {k G : Type u} [Field k] [Group G] [Finite G]
    {C D : Type*} [Category* C] [Category* D]
    [TensorCategory k C] [CategoricalGroupAction G C] [TensorGroupAction k G C]
    [TensorCategory k D] [CategoricalGroupAction G D] [TensorGroupAction k G D]
    (F H : ModuleFunctor (Discrete G) C D)
    [F.toFunctor.Monoidal] [F.toFunctor.Additive] [F.toFunctor.Linear k]
    [H.toFunctor.Monoidal] [H.toFunctor.Additive] [H.toFunctor.Linear k]

local notation "T" => F.toFunctor
local notation "S" => H.toFunctor

/-- Equivariantization is full on monoidal transformations over Rep(G). -/
theorem exists_mapTransformation
    (hF : ∀ g : G, (lineatorIso (T) g).hom.IsMonoidal)
    (hH : ∀ g : G, (lineatorIso (S) g).hom.IsMonoidal)
    (a : mapFunctor F ⟶ mapFunctor H)
    (mon : letI := mapFunctorMonoidal F hF
           letI := mapFunctorMonoidal H hH
           a.IsMonoidal)
    (comm : ∀ V : FDRep k G, (RegularRep.comparison F k hF).hom.app V ≫
      a.app (RegularRep.object C V) = (RegularRep.comparison H k hH).hom.app V) :
    ∃ b : F ⟶ H, b.hom.IsMonoidal ∧ mapTransformation b = a := by
  obtain ⟨b,e⟩ := (forget_generates G C).exists_natTrans (G := T) (G' := S)
    (fun X => (a.app X).hom) (fun {X Y} f => naturality_of_rep F H hF hH a mon comm X Y f)
  refine ⟨⟨b,module_of_components F H a b e⟩, ?_,
    NatTrans.ext (funext fun X => Hom.ext (e X))⟩
  apply (forget_generates G C).isMonoidal (π := forget G C) b
  constructor
  · have he := congrArg Hom.hom mon.unit
    rw [comp_ε, comp_ε, Functor.whiskerLeft_app, e]
    change (ε (T) ≫ (T).map (𝟙 _)) ≫ _ = ε (S) ≫ (S).map (𝟙 _)
    erw [(T).map_id, (S).map_id, Category.comp_id, Category.comp_id]
    exact he
  · intro X Y
    have he := congrArg Hom.hom (mon.tensor X Y)
    rw [comp_μ, comp_μ, Functor.whiskerLeft_app, Functor.whiskerLeft_app,
      Functor.whiskerLeft_app, e, e, e]
    change (μ (T) X.obj Y.obj ≫ (T).map (𝟙 _)) ≫ _ =
      _ ≫ μ (S) X.obj Y.obj ≫ (S).map (𝟙 _)
    erw [(T).map_id, (S).map_id, Category.comp_id, Category.comp_id]
    exact he

end
end CatLib.EquivariantObject
