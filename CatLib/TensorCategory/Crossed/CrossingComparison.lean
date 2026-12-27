/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:01:35 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.RecoverCrossing
public import CatLib.TensorCategory.Equivariantization.MonoidalFunctor

/-! # Crossed braidings detected on equivariant functors

Precompose a gauged braiding by the identity columns of two induced objects.
The resulting column has exactly one possible output degree. This argument
detects compatibility with crossings along equivariant functors as well as
on a fixed category.
-/

@[expose] public section
noncomputable section
namespace CatLib.CrossedBraiding

open CategoryTheory MonoidalCategory Limits CategoricalGroupAction EquivariantObject
open Functor.LaxMonoidal
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {k G C D : Type*} [Field k] [IsAlgClosed k] [Group G]
    [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
    [CategoricalGroupAction G C] [TensorGroupAction k G C]
    {γ : FusionGrading k C G} (B : CrossedBraiding γ)

/-- The value of a gauged crossing after two arbitrary columns, only the
source object of the first column being homogeneous. -/
@[reassoc] theorem gauged_column {X Y : C} {g : G} (hx : γ.component k C g X)
    {U V : EquivariantObject G C} (p : X ⟶ U.obj) (q : Y ⟶ V.obj) :
    (p ⊗ₘ q) ≫ (B.gaugedIso U V).hom.hom =
      (B.cross hx Y).hom ≫ (((act C g).map q ≫ (V.u g).hom) ⊗ₘ p) := by
  change (_ ⊗ₘ _) ≫ (B.exchange U.obj V).hom = _
  rw [tensorHom_def', Category.assoc, B.exchange_left, ← Category.assoc,
    B.exchange_homogeneous hx, B.withIso_hom, B.naturality_right_assoc]
  simp only [Category.assoc]
  rw [← comp_whiskerRight_assoc, tensorHom_def]

variable [Finite G] [Category* D] [FusionCategory k D] [Fintype (SimpleClass D)]
    [CategoricalGroupAction G D] [TensorGroupAction k G D]
    {τ : FusionGrading k D G} (A : CrossedBraiding τ)
    (F : ModuleFunctor (Discrete G) C D) [F.toFunctor.Monoidal]

local notation "L" => ModuleFunctor.toFunctor F

omit [IsAlgClosed k] [Fintype (SimpleClass C)] [TensorGroupAction k G C]
  [FusionCategory k D] [Fintype (SimpleClass D)] [TensorGroupAction k G D] [F.toFunctor.Monoidal] in
/-- Equivariance of the functor translates the identity column into the
corresponding summand of the image of induction. -/
theorem map_induction_column (Y : C) (h : G) :
    (act D h).map ((L).map (inductionι G Y)) ≫
      ((mapObject F ((induction G C).obj Y)).u h).hom =
    (lineatorIso (L) h).hom.app Y ≫ (L).map (biproduct.ι (orbit G Y) h) := by
  let Z := (induction G C).obj Y
  change _ ≫ (lineatorIso (L) h).hom.app Z.obj ≫ (L).map (Z.u h).hom = _
  erw [← Category.assoc, (lineatorIso (L) h).hom.naturality (inductionι G Y),
    Category.assoc]
  change _ ≫ (L).map ((act C h).map (inductionι G Y)) ≫ (L).map (inductionAction Y h).hom = _
  rw [← Functor.map_comp, map_inductionι]

/-- The ordinary braided-functor axiom after gauging, for the canonical
tensor structure on the induced functor. -/
def PreservesGauging : Prop :=
  ∀ U V : EquivariantObject G C, μ (L) U.obj V.obj ≫ (L).map (B.gaugedIso U V).hom.hom =
    (A.gaugedIso (mapObject F U) (mapObject F V)).hom.hom ≫ μ (L) V.obj U.obj

omit [Finite G] in
/-- The categorical braided-functor axiom implies the underlying equation. -/
theorem preservesGauging_of_braided (line : ∀ g : G, (lineatorIso (L) g).hom.IsMonoidal)
    (braid :
      letI := B.gauging
      letI := A.gauging
      letI := mapFunctorMonoidal F line
      ∀ U V, μ (mapFunctor F) U V ≫ (mapFunctor F).map (β_ U V).hom =
        (β_ ((mapFunctor F).obj U) ((mapFunctor F).obj V)).hom ≫ μ (mapFunctor F) V U) :
    B.PreservesGauging A F := by
  intro U V
  exact congrArg EquivariantObject.Hom.hom (braid U V)

variable (p : B.PreservesGauging A F)
include p

/-- Testing the target on any homogeneous column of the image suffices.
This allows the image of a simple object to have several summands. -/
theorem induction_column_comparison_map {X : C} {g h : G} (hx : γ.component k C g X)
    {W : D} (hf : τ.component k D h W) (f : W ⟶ (L).obj X) (Y : C) :
    f ▷ (L).obj Y ≫ μ (L) X Y ≫ (L).map (B.cross hx Y).hom ≫
        (L).map (biproduct.ι (orbit G Y) g ⊗ₘ inductionι G X) =
      (A.cross hf ((L).obj Y)).hom ≫ ((lineatorIso (L) h).hom.app Y ⊗ₘ f) ≫
        μ (L) ((act C h).obj Y) X ≫ (L).map (biproduct.ι (orbit G Y) h ⊗ₘ inductionι G X) := by
  let U := (induction G C).obj X
  let V := (induction G C).obj Y
  have t := congrArg (((f ≫ (L).map (inductionι G X)) ⊗ₘ (L).map (inductionι G Y)) ≫ ·) (p U V)
  have l : (f ≫ (L).map (inductionι G X)) ⊗ₘ (L).map (inductionι G Y) =
      f ▷ (L).obj Y ≫ ((L).map (inductionι G X) ⊗ₘ (L).map (inductionι G Y)) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp]
  erw [A.gauged_column_assoc hf (U := mapObject F U) (V := mapObject F V)
      (f ≫ (L).map (inductionι G X)) ((L).map (inductionι G Y)),
    map_induction_column F Y h, ← tensorHom_comp_tensorHom, l, Category.assoc,
    μ_natural_assoc, ← Functor.map_comp, B.induction_column hx Y, Functor.map_comp,
    Category.assoc, μ_natural] at t
  exact t

/-- Before projection, the source and target crossings produce columns
in the summands indexed by their respective degrees. -/
theorem induction_column_comparison {X : C} {g h : G} (hx : γ.component k C g X)
    (hf : τ.component k D h ((L).obj X)) (Y : C) :
    μ (L) X Y ≫ (L).map (B.cross hx Y).hom ≫
        (L).map (biproduct.ι (orbit G Y) g ⊗ₘ inductionι G X) =
      (A.cross hf ((L).obj Y)).hom ≫ (lineatorIso (L) h).hom.app Y ▷ (L).obj X ≫
        μ (L) ((act C h).obj Y) X ≫ (L).map (biproduct.ι (orbit G Y) h ⊗ₘ inductionι G X) := by
  simpa only [id_whiskerRight, Category.id_comp, tensorHom_id] using
    B.induction_column_comparison_map A F p hx hf (𝟙 _) Y

end CatLib.CrossedBraiding
