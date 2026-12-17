/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:28:44 +08:00
-/
module

public import CatLib.Models.FiniteGroupRepresentations.RegularColumns
public import CatLib.Models.FiniteGroupRepresentations.ModuleSeparator
public import CatLib.TensorCategory.Module.ActionDualAdjunction

/-! # Regular frames on a module category (EGNO 7.12.20)

The column and row maps on the right regular module descend along the
split action of the function algebra on a left module. Thus the action
of any representation on its carrier admits coordinates, in every
characteristic. No choice of basis enters the individual columns.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteGroupRepresentations.ModuleFrame
open CategoryTheory MonoidalCategory MonoidalLeftAction MonObj Limits
open scoped MonoidalLeftAction TensorProduct
set_option backward.isDefEq.respectTransparency false

universe u w
variable {k G : Type u} [Field k] [Group G] [Fintype G]
  {M : Type w} [Category.{u} M] [Abelian M] [Linear k M]
  [MonoidalLeftAction (FDRep k G) M] [LinearModuleCategory (FDRep k G) M k]
local notation "A" => Mon.X (functionAlgebra k G)
local notation "T" => leftActionMonad M (A)
variable (S : CatLib.LeftActionModules M (functionAlgebra k G).X) (V : FDRep k G)

section
omit [Abelian M] [Linear k M] [LinearModuleCategory (FDRep k G) M k]

theorem action_assoc :
    (A) ⊴ₗ S.a ≫ S.a = (αₗ (A) (A) S.A).inv ≫ pointwise k G ⊵ₗ S.A ≫ S.a := by
  rw [← Category.assoc]
  exact S.assoc.symm

theorem split_mul :
    (T).η.app ((A) ⊙ₗ S.A) ≫ ((αₗ (A) (A) S.A).inv ≫ pointwise k G ⊵ₗ S.A) = 𝟙 ((A) ⊙ₗ S.A) :=
  (T).left_unit S.A

theorem unit_natural : S.a ≫ (T).η.app S.A = (T).η.app ((A) ⊙ₗ S.A) ≫ (A) ⊴ₗ S.a :=
  (T).η.naturality S.a

end

/-- The column at a vector on the underlying object of an algebra module. -/
def col : V →ₗ[k] (S.A ⟶ V ⊙ₗ S.A) where
  toFun v := (T).η.app S.A ≫ column V v ⊵ₗ S.A ≫ (αₗ V (A) S.A).hom ≫ V ⊴ₗ S.a
  map_add' v w := by
    let : (actionRight (FDRep k G) S.A).Additive :=
      Functor.additive_of_preserves_binary_products _
    have h := (actionRight (FDRep k G) S.A).map_add (f := columns V v) (g := columns V w)
    change (column V v + column V w) ⊵ₗ S.A = column V v ⊵ₗ S.A + column V w ⊵ₗ S.A at h
    rw [show column V (v+w) = column V v + column V w from (columns V).map_add v w,
      h, Preadditive.add_comp, Preadditive.comp_add]
  map_smul' a v := by
    have h := (actionRight (FDRep k G) S.A).map_smul a (columns V v)
    change (a • column V v) ⊵ₗ S.A = a • column V v ⊵ₗ S.A at h
    rw [show column V (a • v) = a • column V v from (columns V).map_smul a v,
      h, Linear.smul_comp, Linear.comp_smul]
    rfl

@[reassoc] theorem action_col (v : V) :
    S.a ≫ col S V v = column V v ⊵ₗ S.A ≫ (αₗ V (A) S.A).hom ≫ V ⊴ₗ S.a := by
  let p := column V v ⊵ₗ S.A ≫ (αₗ V (A) S.A).hom ≫ V ⊴ₗ S.a
  have bal : (A) ⊴ₗ S.a ≫ p =
      ((αₗ (A) (A) S.A).inv ≫ pointwise k G ⊵ₗ S.A) ≫ p := by
    dsimp [p]
    rw [action_exchange_assoc, tensor_actionHomRight, Category.assoc, Category.assoc,
      Iso.inv_hom_id_assoc, ← actionHomRight_comp, action_assoc, Category.assoc,
      ← comp_actionHomLeft_assoc, ← column_mul, comp_actionHomLeft, comp_actionHomLeft,
      whiskerRight_actionHomLeft, whiskerLeft_actionHomLeft, actionAssociator_hom]
    simp only [actionHomRight_comp, Category.assoc, Iso.inv_hom_id_assoc]
    erw [Iso.inv_hom_id_assoc]
    rfl
  change S.a ≫ (T).η.app S.A ≫ p = p
  erw [← Category.assoc, unit_natural, Category.assoc, bal, ← Category.assoc, split_mul,
    Category.id_comp]

/-- The dual coordinate, induced by a linear functional. -/
def coord (l : V →ₗ[k] k) : V ⊙ₗ S.A ⟶ S.A :=
  V ⊴ₗ (T).η.app S.A ≫ (αₗ V (A) S.A).inv ≫ row V l ⊵ₗ S.A ≫ S.a

omit [Abelian M] [Linear k M] [LinearModuleCategory (FDRep k G) M k] in
@[reassoc] theorem action_coord (l : V →ₗ[k] k) :
    V ⊴ₗ S.a ≫ coord S V l = (αₗ V (A) S.A).inv ≫ row V l ⊵ₗ S.A ≫ S.a := by
  let p := (αₗ V (A) S.A).inv ≫ row V l ⊵ₗ S.A ≫ S.a
  have bal : V ⊴ₗ ((A) ⊴ₗ S.a) ≫ p =
      V ⊴ₗ ((αₗ (A) (A) S.A).inv ≫ pointwise k G ⊵ₗ S.A) ≫ p := by
    apply (cancel_epi (αₗ V (A) ((A) ⊙ₗ S.A)).hom).mp
    dsimp [p]
    rw [← tensor_actionHomRight_assoc,
      action_exchange_assoc, action_assoc, actionHomLeft_action,
      Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, ← comp_actionHomLeft_assoc, row_mul,
      comp_actionHomLeft, comp_actionHomLeft, actionAssociator_hom, whiskerLeft_actionHomLeft]
    simp only [actionHomRight_comp, Category.assoc, Iso.inv_hom_id_assoc]
    rfl
  change V ⊴ₗ S.a ≫ V ⊴ₗ _ ≫ p = p
  erw [← actionHomRight_comp_assoc, unit_natural, actionHomRight_comp, Category.assoc, bal,
    ← actionHomRight_comp_assoc, split_mul, actionHomRight_id, Category.id_comp]

theorem col_coord (v : V) (l : V →ₗ[k] k) :
    col S V v ≫ coord S V l = l v • 𝟙 S.A := by
  let : IsSplitEpi S.a := IsSplitEpi.mk' ⟨(T).η.app S.A, S.unit⟩
  apply (cancel_epi S.a).mp
  have sm := (actionRight (FDRep k G) S.A).map_smul (l v) (𝟙 (A))
  change (l v • 𝟙 (A)) ⊵ₗ S.A = l v • (𝟙 (A) ⊵ₗ S.A) at sm
  erw [action_col_assoc, action_coord, Iso.hom_inv_id_assoc, ← comp_actionHomLeft_assoc,
    column_row, sm, id_actionHomLeft, Linear.smul_comp, Category.id_comp,
    Linear.comp_smul, Category.comp_id]

/-- A choice of basis gives a resolution of the identity on each translate. -/
theorem sum_coord_col {ι : Type*} [Fintype ι] (b : Module.Basis ι k V) :
    ∑ i, coord S V (b.coord i) ≫ col S V (b i) = 𝟙 (V ⊙ₗ S.A) := by
  let : IsSplitEpi S.a := IsSplitEpi.mk' ⟨(T).η.app S.A, S.unit⟩
  let : Epi (V ⊴ₗ S.a) := inferInstanceAs (Epi ((actionLeft M V).map S.a))
  let : (actionRight (FDRep k G) S.A).Additive :=
    Functor.additive_of_preserves_binary_products _
  apply (cancel_epi (V ⊴ₗ S.a)).mp
  rw [Preadditive.comp_sum, Category.comp_id]
  have hs := (actionRight (FDRep k G) S.A).map_sum
    (fun i => row V (b.coord i) ≫ column V (b i)) Finset.univ
  rw [sum_row_column, CategoryTheory.Functor.map_id] at hs
  change 𝟙 ((V ⊗ (A)) ⊙ₗ S.A) = ∑ i, (row V (b.coord i) ≫ column V (b i)) ⊵ₗ S.A at hs
  simp only [action_coord_assoc, action_col, ← comp_actionHomLeft_assoc]
  erw [← Preadditive.comp_sum, ← Preadditive.sum_comp, ← hs, Category.id_comp,
    Iso.inv_hom_id_assoc]

theorem col_natural {W : FDRep k G} (f : V ⟶ W) (v : V) :
    col S V v ≫ f ⊵ₗ S.A = col S W (f.hom.hom.hom v) := by
  let : IsSplitEpi S.a := IsSplitEpi.mk' ⟨(T).η.app S.A, S.unit⟩
  apply (cancel_epi S.a).mp
  erw [action_col_assoc, action_col, action_exchange, actionHomLeft_action,
    Category.assoc, Iso.hom_inv_id_assoc, Category.assoc, ← comp_actionHomLeft_assoc, column_natural]

theorem col_unit : col S (𝟙_ (FDRep k G)) (1 : k) ≫ (λₗ[FDRep k G] S.A).hom = 𝟙 S.A := by
  let : IsSplitEpi S.a := IsSplitEpi.mk' ⟨(T).η.app S.A, S.unit⟩
  apply (cancel_epi S.a).mp
  erw [action_col_assoc, ← actionUnitIso_hom_naturality, ← leftUnitor_actionHom_assoc,
    column_unit, inv_hom_actionHomLeft_assoc, Category.comp_id]

theorem col_tensor (W : FDRep k G) (v : V) (w : W) :
    col S (V ⊗ W) (v ⊗ₜ[k] w) ≫ (αₗ V W S.A).hom = col S V v ≫ V ⊴ₗ col S W w := by
  let : IsSplitEpi S.a := IsSplitEpi.mk' ⟨(T).η.app S.A, S.unit⟩
  apply (cancel_epi S.a).mp
  have eq : column (V ⊗ W) (v ⊗ₜ[k] w) ≫ (α_ V W (A)).hom =
      column V v ≫ V ◁ column W w := by
    rw [← column_tensor, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  erw [action_col_assoc, action_col_assoc, tensor_actionHomRight, Category.assoc,
    Category.assoc, Iso.inv_hom_id, Category.comp_id, ← associator_actionHom_assoc,
    ← comp_actionHomLeft_assoc, eq, comp_actionHomLeft, whiskerLeft_actionHomLeft,
    ← actionHomRight_comp V S.a (col S W w), action_col]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, actionHomRight_comp]

end CatLib.FiniteGroupRepresentations.ModuleFrame
