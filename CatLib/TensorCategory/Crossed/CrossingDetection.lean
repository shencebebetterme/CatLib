/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:03:28 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.CrossingComparison

/-! # Gauging reflects preservation of the grading and crossed braiding

For a tensor functor compatible with the group actions, braidedness
on equivariantizations already implies compatibility with every homogeneous
crossing. No faithfulness of either grading is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.CrossedBraiding

open CategoryTheory MonoidalCategory Limits CategoricalGroupAction EquivariantObject
open Functor.LaxMonoidal
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable {k G C D : Type*} [Field k] [IsAlgClosed k] [Group G] [Finite G]
    [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
    [CategoricalGroupAction G C] [TensorGroupAction k G C]
    {γ : FusionGrading k C G} {B : CrossedBraiding γ}
    [Category* D] [FusionCategory k D] [Fintype (SimpleClass D)]
    [CategoricalGroupAction G D] [TensorGroupAction k G D]
    {τ : FusionGrading k D G} {A : CrossedBraiding τ}
    {F : ModuleFunctor (Discrete G) C D} [F.toFunctor.Monoidal]
    (p : B.PreservesGauging A F)

local notation "L" => ModuleFunctor.toFunctor F
include p

/-- For objects of matching degrees, projection onto that degree gives
the crossed braided functor diagram. -/
theorem PreservesGauging.cross {X : C} {g : G} (hx : γ.component k C g X)
    (hf : τ.component k D g ((L).obj X)) (Y : C) :
    μ (L) X Y ≫ (L).map (B.cross hx Y).hom =
      (A.cross hf ((L).obj Y)).hom ≫ (lineatorIso (L) g).hom.app Y ▷ (L).obj X ≫
        μ (L) ((act C g).obj Y) X := by
  have h := B.induction_column_comparison A F p hx hf Y
  let q := biproduct.π (orbit G Y) g ⊗ₘ inductionπ G X
  have e := congrArg (· ≫ (L).map q) h
  have id : (biproduct.ι (orbit G Y) g ⊗ₘ inductionι G X) ≫ q = 𝟙 _ := by
    dsimp only [q]
    rw [tensorHom_comp_tensorHom, biproduct.ι_π_self, inductionι_π, tensorHom_id, id_whiskerRight]
  simp only [Category.assoc] at e
  rw [← Functor.map_comp _ _ q, id, (L).map_id, Category.comp_id, Category.comp_id] at e
  exact e

variable [F.toFunctor.PreservesZeroMorphisms]

/-- Every nonzero homogeneous column in the image lies in the original
degree, even when the image of a simple object splits. -/
theorem PreservesGauging.degree_eq_of_column {X : C} {W : D} {g h : G}
    (hx : γ.component k C g X) (hf : τ.component k D h W)
    (f : W ⟶ (L).obj X) (nz : f ≠ 0) : h = g := by
  by_contra ne
  let Y := 𝟙_ C
  have eq := B.induction_column_comparison_map A F p hx hf f Y
  let q := biproduct.π (orbit G Y) g ⊗ₘ inductionπ G X
  have e := congrArg (· ≫ (L).map q) eq
  have id : (biproduct.ι (orbit G Y) g ⊗ₘ inductionι G X) ≫ q = 𝟙 _ := by
    dsimp only [q]
    rw [tensorHom_comp_tensorHom, biproduct.ι_π_self, inductionι_π,
      tensorHom_id, id_whiskerRight]
  have z : (biproduct.ι (orbit G Y) h ⊗ₘ inductionι G X) ≫ q = 0 := by
    dsimp only [q]
    rw [tensorHom_comp_tensorHom, biproduct.ι_π_ne _ ne, inductionι_π, tensorHom_id,
      MonoidalPreadditive.zero_whiskerRight]
  simp only [Category.assoc] at e
  rw [← Functor.map_comp _ _ q, id, (L).map_id, Category.comp_id,
    ← Functor.map_comp _ _ q, z, (L).map_zero, comp_zero, comp_zero, comp_zero] at e
  have t : f ▷ (L).obj Y = 0 :=
    (cancel_mono (μ (L) X Y ≫ (L).map (B.cross hx Y).hom)).mp (by rw [e, zero_comp])
  have a : f ▷ (𝟙_ D) = 0 := by
    apply (cancel_mono ((L).obj X ◁ ε (L))).mp
    erw [← whisker_exchange, t, comp_zero, zero_comp]
  exact nz ((cancel_epi (ρ_ W).hom).mp (by rw [← rightUnitor_naturality, a, zero_comp, comp_zero]))

/-- Gauging reflects preservation of each homogeneous component by an
equivariant tensor functor. Neither dominance nor fullness is required. -/
theorem PreservesGauging.component {X : C} {g : G} (hx : γ.component k C g X) :
    τ.component k D g ((L).obj X) := by
  rintro i ⟨f,nz⟩
  exact p.degree_eq_of_column hx ((τ.component_simple_rep _ i).mpr rfl) f nz

/-- A nonzero object of homogeneous image keeps its degree. -/
theorem PreservesGauging.degree_eq [F.toFunctor.Faithful] {X : C} {g h : G} (nz : ¬ IsZero X)
    (hx : γ.component k C g X) (hf : τ.component k D h ((L).obj X)) : h = g := by
  apply p.degree_eq_of_column hx hf (𝟙 _)
  intro e
  apply nz
  exact (IsZero.iff_id_eq_zero _).mpr ((L).map_eq_zero_iff.mp (by rw [(L).map_id, e]))

end CatLib.CrossedBraiding
