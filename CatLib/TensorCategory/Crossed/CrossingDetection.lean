/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:03:28 +08:00
-/
module

public import CatLib.TensorCategory.Crossed.CrossingComparison

/-! # Gauging reflects preservation of the grading and crossed braiding

For a tensor equivalence compatible with the group actions, braidedness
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

variable [F.toFunctor.IsEquivalence]

/-- A nonzero object cannot change degree. The column in the original
degree would be simultaneously invertible and zero. -/
theorem PreservesGauging.degree_eq {X : C} {g h : G} (nz : ¬ IsZero X)
    (hx : γ.component k C g X) (hf : τ.component k D h ((L).obj X)) : h = g := by
  by_contra ne
  let Y := 𝟙_ C
  have eq := B.induction_column_comparison A F p hx hf Y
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
  have b : (L).map (B.cross hx Y).hom = 0 := (cancel_epi (μ (L) X Y)).mp (by rw [e, comp_zero])
  have hz := (L).map_eq_zero_iff.mp b
  have zero : IsZero (X ⊗ Y) := (IsZero.iff_id_eq_zero _).mpr
    (by rw [← (B.cross hx Y).hom_inv_id, hz, zero_comp])
  exact nz (zero.of_iso (ρ_ X).symm)

/-- A gauged braided equivariant equivalence preserves all homogeneous
components, not just the degrees of simple representatives. -/
theorem PreservesGauging.component {X : C} {g : G} (hx : γ.component k C g X) :
    τ.component k D g ((L).obj X) := by
  rintro i ⟨f,nz⟩
  let Y := (L).objPreimage i.rep
  let e : (L).obj Y ≅ i.rep := (L).objObjPreimageIso i.rep
  have : Simple ((L).obj Y) := Simple.of_iso e
  have : Simple Y := (L).simple_of_simple_obj Y
  let j := SimpleClass.of Y
  let d : j.rep ≅ Y := SimpleClass.repOfIso Y
  let a := (L).preimage (e.hom ≫ f)
  have ha : d.hom ≫ a ≠ 0 := by
    intro h
    have z : a = 0 := (cancel_epi d.hom).mp (by rw [h,comp_zero])
    have eq : (L).map a = e.hom ≫ f := (L).map_preimage _
    exact nz ((cancel_epi e.hom).mp (by rw [← eq, z, (L).map_zero, comp_zero]))
  have hj := hx j ⟨_, ha⟩
  have hy : γ.component k C g Y :=
    (γ.component k C g).prop_of_iso d ((γ.component_simple_rep g j).mpr hj)
  have hf : τ.component k D (τ.degree i) ((L).obj Y) :=
    (τ.component k D _).prop_of_iso e.symm ((τ.component_simple_rep _ i).mpr rfl)
  exact p.degree_eq (Simple.not_isZero Y) hy hf

end CatLib.CrossedBraiding
