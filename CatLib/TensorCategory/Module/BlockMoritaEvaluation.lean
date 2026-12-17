/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:08:32 +08:00
-/
module

public import CatLib.TensorCategory.Module.BlockMoritaProjection
public import CatLib.TensorCategory.Module.FunctorCokernel
public import CatLib.CategoryTheory.Linear.ChosenInverse

/-! # Evaluation identifies the blocks of a multitensor category (EGNO 7.17.5)

For summands `U,V ↪ 𝟙`, the component `Cᵤᵥ` consists of objects with left
support on `U` and right support on `V`. Evaluation at `U` takes a module
functor between the corresponding columns to this component. Its inverse
is right translation by the indicated object.
-/

@[expose] public section
noncomputable section
namespace CatLib.BlockMorita

open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open RightExactModuleFunctor
open scoped CatLib.SerreSubcategory MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

section Support

variable {C : Type*} [Category* C] [MonoidalCategory C]
    {U V : C} (u : Retract U (𝟙_ C)) (v : Retract V (𝟙_ C))

/-- The simultaneous left and right support conditions on an object. -/
def block : ObjectProperty C := fun X => IsIso (u.i ▷ X) ∧ column v X

/-- The component subcategory `Cᵤᵥ` in (4.1). -/
abbrev Block := (block u v).FullSubcategory

/-- The canonical left unit comparison within this block. -/
def rowIso (X : Block u v) : U ⊗ X.obj ≅ X.obj := by
  letI : IsIso (u.i ▷ X.obj) := X.property.1
  exact asIso (u.i ▷ X.obj) ≪≫ λ_ X.obj

@[simp] theorem rowIso_hom (X : Block u v) :
    (rowIso u v X).hom = u.i ▷ X.obj ≫ (λ_ X.obj).hom := rfl

end Support

variable (k : Type*) [Field k] {C : Type*} [Category* C] [FiniteMultitensorCategory k C]
    {U V : C} (u : Retract U (𝟙_ C)) (v : Retract V (𝟙_ C))

local notation "R" => RightExactModuleFunctor C (Column u) (Column v) k

/-- Every map of values at the column unit extends uniquely to an equivariant map. -/
def evaluationFullyFaithful :
    (RightExactModuleFunctor.evaluation k C (Column v) (columnUnit k u)).FullyFaithful := by
  letI := columnLinear k v
  let P := project k u
  let r := precomposeFullyFaithful (Column v) P (projectAdjunction k u)
  letI := r.faithful
  letI := r.full
  let W := precompose (Column v) P ⋙ (regularEquivalence k C (Column v)).functor
  let E := RightExactModuleFunctor.evaluation k C (Column v) (columnUnit k u)
  let t : W ≅ E := NatIso.ofComponents
    (fun H => H.obj.toFunctor.mapIso (λₗ[C] (columnUnit k u))) (by
      intro H I a
      exact (a.hom.hom.naturality (λₗ[C] (columnUnit k u)).hom).symm)
  letI : E.Full := Functor.Full.of_iso t
  letI : E.Faithful := Functor.Faithful.of_iso t
  exact Functor.FullyFaithful.ofFullyFaithful E

/-- The two ways of multiplying a unit summand by itself agree. -/
theorem unit_mul :
    u.i ▷ U ≫ (λ_ U).hom = U ◁ u.i ≫ (ρ_ U).hom := by
  apply (cancel_mono u.i).mp
  rw [Category.assoc, Category.assoc, ← leftUnitor_naturality, ← rightUnitor_naturality,
    unitors_equal, whisker_exchange_assoc]

include k in
theorem unit_row : IsIso (u.i ▷ U) := by
  let := MultiringCategory.isIso_whiskerLeft_unit_subobject k u.i
  rw [show u.i ▷ U = (U ◁ u.i ≫ (ρ_ U).hom) ≫ (λ_ U).inv by
    rw [← unit_mul k u, Category.assoc, Iso.hom_inv_id, Category.comp_id]]
  infer_instance

/-- Equivariance forces the left support condition at the column unit. -/
theorem evaluation_mem (H : R) : block u v (H.obj.toFunctor.obj (columnUnit k u)).obj := by
  let X := columnUnit k u
  let L := H.obj.toFunctor
  refine ⟨?_, (L.obj X).property⟩
  let := unit_row k u
  let : IsIso ((column u).ι.map (u.i ⊵ₗ X)) := inferInstanceAs (IsIso (u.i ▷ U))
  let : IsIso (u.i ⊵ₗ X) := isIso_of_reflects_iso (u.i ⊵ₗ X) (column u).ι
  let : IsIso (u.i ⊵ₗ L.obj X) := by
    have eq := Functor.LaxLeftLinear.μₗ_naturality_left L u.i X
    rw [show u.i ⊵ₗ L.obj X = Functor.LaxLeftLinear.μₗ L U X ≫ L.map (u.i ⊵ₗ X) ≫
        inv (Functor.LaxLeftLinear.μₗ L (𝟙_ C) X) by
      rw [← Category.assoc, ← eq, Category.assoc, IsIso.hom_inv_id, Category.comp_id]]
    infer_instance
  exact inferInstanceAs (IsIso ((column v).ι.map (u.i ⊵ₗ L.obj X)))

/-- The comparison to the ambient full subcategory, on objects and on maps. -/
def evaluateBlock : R ⥤ Block u v :=
  (block u v).lift
    (RightExactModuleFunctor.evaluation k C (Column v) (columnUnit k u) ⋙ (column v).ι)
    (evaluation_mem k u v)

/-- Right multiplication by an object in the block as a functor between columns. -/
def translate (X : Block u v) : R := by
  letI := columnLinear k v
  let I : RightExactModuleFunctor C (Column u) C k :=
    ⟨fullSubcategoryModuleInclusion (column u) (columnClosed u),
      inferInstanceAs (PreservesFiniteColimits (column u).ι),
      inferInstanceAs ((column u).ι.Linear k)⟩
  exact (precompose (Column v) I).obj (DualModuleCategory.orbitModuleFunctor k
    (⟨X.obj, X.property.2⟩ : Column v))

/-- The equivalence identifies the chosen inverse on objects with right
multiplication and has the left unitor of the block as counit. -/
def blockEquivalence : R ≌ Block u v := by
  letI := (evaluationFullyFaithful k u v).faithful
  letI := (evaluationFullyFaithful k u v).full
  letI : (evaluateBlock k u v).Full := by unfold evaluateBlock; infer_instance
  letI : (evaluateBlock k u v).Faithful := by unfold evaluateBlock; infer_instance
  exact equivalenceOfLifts (evaluateBlock k u v) (.ofFullyFaithful _) (translate k u v)
    (fun X => (block u v).isoMk (rowIso u v X))

instance [∀ X : C, (actionLeft (Column v) X).Additive] :
    (blockEquivalence k u v).functor.Additive where
  map_add := by intros; rfl

instance [∀ X : C, (actionLeft (Column v) X).Additive]
    [∀ X : C, (actionLeft (Column v) X).Linear k] :
    (blockEquivalence k u v).functor.Linear k where
  map_smul := by intros; rfl

theorem blockEquivalence_inverse_obj (X : Block u v) (m : Column u) :
    (((blockEquivalence k u v).inverse.obj X).obj.toFunctor.obj m).obj = m.obj ⊗ X.obj := rfl

/-- A map in the component acts on every object by tensoring on the left. -/
theorem blockEquivalence_inverse_map {X Y : Block u v} (f : X ⟶ Y) (m : Column u) :
    (((blockEquivalence k u v).inverse.map f).hom.hom.app m).hom = m.obj ◁ f.hom := by
  let I := fullSubcategoryModuleInclusion (column u) (columnClosed u)
  let Z (A : Block u v) : Column v := ⟨A.obj, A.property.2⟩
  let g : Z X ⟶ Z Y := (column v).homMk f.hom
  let a : translate k u v X ⟶ translate k u v Y :=
    ObjectProperty.homMk (ModuleFunctor.whiskerLeft I ((ModuleFunctor.regularAction C (Column v)).map g))
  have eq : (blockEquivalence k u v).inverse.map f = a := by
    apply (blockEquivalence k u v).functor.map_injective
    rw [Equivalence.fun_inv_map]
    apply (block u v).hom_ext
    change (rowIso u v X).hom ≫ f.hom ≫ (rowIso u v Y).inv = U ◁ f.hom
    apply (cancel_mono (rowIso u v Y).hom).mp
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, rowIso_hom,
      rowIso_hom, Category.assoc, whisker_exchange_assoc, leftUnitor_naturality]
  rw [eq]
  rfl

end CatLib.BlockMorita
