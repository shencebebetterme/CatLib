/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 21:52:09 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.DeligneTrace
public import CatLib.CategoryTheory.Semisimple.CompositionSewing
public import CatLib.CategoryTheory.Monoidal.Duality.RigidLinear
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # The object representing two-sided evaluation

For §8.1 of Hexagon 2612.01644v2 write the summands in the order
`jᘁ ⊠ j`. This reindexes the simple labels by duality and lets us
use the chosen evaluation of each right dual. Sewing through the
simple labels gives the universal property for all external pairs.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.DiagonalObject
open CategoryTheory MonoidalCategory MonoidalOpposite FusionCenter Limits Semisimple
open scoped TensorProduct CategoryTheory.Prod Classical
attribute [local instance] FusionCategory.reverseTensor Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

universe l v
variable (k : Type l) [Field k] {C E : Type*} [Category.{v} C] [Category.{v} E]
    [FusionCategory k C] [FusionCategory k E]
    (T : DeligneTensorProduct.{v, max (v+1) l} k C Cᴹᵒᵖ E)

local notation "J" => T.tensor.obj
variable {X Y U V : C}

/-- A column from `X` into the dual of `U` is an evaluation on `X ⊗ U`. -/
def uncurry (X U : C) : (X ⟶ (Uᘁ : C)) ≃ₗ[k] (X ⊗ U ⟶ 𝟙_ C) :=
  Linear.homCongr k (Iso.refl X) (λ_ (Uᘁ : C)).symm ≪≫ₗ
    (tensorRightHomLinearEquiv k X U (Uᘁ : C) (𝟙_ C)).symm

theorem uncurry_apply (f : X ⟶ (Uᘁ : C)) :
    uncurry k X U f = f ▷ U ≫ ε_ U (Uᘁ) := by
  change ((𝟙 X ≫ f) ≫ (λ_ (Uᘁ : C)).inv) ▷ U ≫ (α_ (𝟙_ C) (Uᘁ : C) U).hom ≫
    (𝟙_ C) ◁ ε_ U (Uᘁ) ≫ (ρ_ (𝟙_ C)).hom = _
  monoidal

def shift (X Y : C) : (X ⊗ Y ⟶ 𝟙_ C) ≃ₗ[k] (Y ⟶ (ᘁX : C) ⊗ 𝟙_ C) :=
  tensorLeftHomLinearEquiv k Y (ᘁX : C) X (𝟙_ C)

theorem shift_naturality (y : Y ⟶ U) (e : X ⊗ U ⟶ 𝟙_ C) :
    shift k X Y (X ◁ y ≫ e) = y ≫ shift k X U e := by
  apply (shift k X Y).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  change _ = (tensorLeftHomEquiv Y (ᘁX : C) X (𝟙_ C)).symm (y ≫ _)
  rw [tensorLeftHomEquiv_symm_naturality]
  exact congrArg (X ◁ y ≫ ·) ((shift k X U).symm_apply_apply e).symm

/-- The summand indexed by an object in the original category. -/
abbrev pair (U : C) : E := (J).obj ((Uᘁ : C), mop U)

abbrev summand (i : SimpleClass C) : E := pair k T i.rep

variable [Fintype (SimpleClass C)]

/-- The diagonal object over which the partial trace is taken. -/
def obj : E := ⨁ summand k T

def ι (i : SimpleClass C) : pair k T i.rep ⟶ obj k T :=
  biproduct.ι (summand k T) i

def π (i : SimpleClass C) : obj k T ⟶ pair k T i.rep :=
  biproduct.π (summand k T) i

theorem total : ∑ i, π k T i ≫ ι k T i = 𝟙 (obj k T) :=
  biproduct.total

def project (W : E) :
    (W ⟶ obj k T) ≃ₗ[k] (∀ i : SimpleClass C, W ⟶ pair k T i.rep) where
  toFun f i := f ≫ π k T i
  invFun f := biproduct.lift (f := summand k T) f
  left_inv f := by
    apply biproduct.hom_ext
    intro i
    rw [biproduct.lift_π]
    rfl
  right_inv f := by funext i; exact biproduct.lift_π _ _
  map_add' f g := by funext i; simp
  map_smul' r f := by funext i; simp

def channel (X Y : C) (i : SimpleClass C) :
    ((J).obj (X, mop Y) ⟶ pair k T i.rep) ≃ₗ[k]
      ((Y ⟶ i.rep) ⊗[k] (i.rep ⟶ (ᘁX : C) ⊗ 𝟙_ C)) :=
  (deligneHom k T X Y (i.repᘁ : C) i.rep).symm ≪≫ₗ
    TensorProduct.comm k _ _ ≪≫ₗ TensorProduct.congr (LinearEquiv.refl k _)
      (uncurry k X i.rep ≪≫ₗ shift k X i.rep)

def channels (X Y : C) :
    ((J).obj (X, mop Y) ⟶ obj k T) ≃ₗ[k] SimpleChannels k Y ((ᘁX : C) ⊗ 𝟙_ C) :=
  project k T _ ≪≫ₗ LinearEquiv.piCongrRight (channel k T X Y) ≪≫ₗ
    (DirectSum.linearEquivFunOnFintype k _ _).symm

theorem channels_pure (i : SimpleClass C) (x : X ⟶ (i.repᘁ : C)) (y : Y ⟶ i.rep) :
    channels k T X Y ((J).map (x ×ₘ y.mop) ≫ ι k T i) =
      DirectSum.lof k _ _ i (y ⊗ₜ[k] shift k X i.rep (uncurry k X i.rep x)) := by
  let e := DirectSum.linearEquivFunOnFintype k (SimpleClass C)
    (fun a ↦ (Y ⟶ a.rep) ⊗[k] (a.rep ⟶ (ᘁX : C) ⊗ 𝟙_ C))
  apply e.injective
  unfold channels
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, e.apply_symm_apply]
  simp only [e, DirectSum.linearEquivFunOnFintype_lof]
  funext j
  change channel k T X Y j (((J).map (x ×ₘ y.mop) ≫ ι k T i) ≫ π k T j) = _
  rw [Category.assoc, ι, π]
  by_cases h : i = j
  · subst j
    rw [biproduct.ι_π_self, Category.comp_id, Pi.single_eq_same, ← deligneHom_tmul]
    simp [channel, -deligneHom_tmul]
  · rw [biproduct.ι_π_ne _ h, comp_zero, map_zero, Pi.single_eq_of_ne (Ne.symm h)]

/-- It is enough to test additive statements on pure maps followed by
the summand inclusions, without choosing bases on the input objects. -/
theorem hom_induction (f : (J).obj (X, mop Y) ⟶ obj k T)
    (P : ((J).obj (X, mop Y) ⟶ obj k T) → Prop)
    (zero : P 0) (add : ∀ f g, P f → P g → P (f + g))
    (pure : ∀ i : SimpleClass C, ∀ (x : X ⟶ (i.repᘁ : C)) (y : Y ⟶ i.rep),
      P ((J).map (x ×ₘ y.mop) ≫ ι k T i)) : P f := by
  have component (i : SimpleClass C) (g : (J).obj (X, mop Y) ⟶ pair k T i.rep) :
      P (g ≫ ι k T i) := by
    obtain ⟨z, rfl⟩ := (deligneHom k T X Y (i.repᘁ : C) i.rep).surjective g
    induction z using TensorProduct.inductionOn with
    | tmul x y => rw [deligneHom_tmul]; exact pure i x y
    | add x y hx hy => rw [map_add, Preadditive.add_comp]; exact add _ _ hx hy
  have h (S : Finset (SimpleClass C)) : P (∑ i ∈ S, f ≫ π k T i ≫ ι k T i) := by
    induction S using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact zero
    | @insert i S hi ih =>
      rw [Finset.sum_insert hi, ← Category.assoc]
      exact add _ _ (component i _) ih
  simpa only [← Preadditive.comp_sum, total, Category.comp_id] using h Finset.univ

variable [IsAlgClosed k]

/-- The evaluation isomorphism on arbitrary external pairs. -/
def evaluate (X Y : C) : ((J).obj (X, mop Y) ⟶ obj k T) ≃ₗ[k] (X ⊗ Y ⟶ 𝟙_ C) :=
  channels k T X Y ≪≫ₗ
    compositionSewEquiv k (fun i ↦ by simp [simpleClass_hom_finrank]) Y _
      (IsMultifusionCategory.semisimple (k := k) _) ≪≫ₗ (shift k X Y).symm

theorem evaluate_pure (i : SimpleClass C) (x : X ⟶ (i.repᘁ : C)) (y : Y ⟶ i.rep) :
    evaluate k T X Y ((J).map (x ×ₘ y.mop) ≫ ι k T i) =
      (x ⊗ₘ y) ≫ ε_ i.rep (i.repᘁ) := by
  apply (shift k X Y).injective
  simp only [evaluate, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, channels_pure]
  change compositionSew k _ _ (DirectSum.lof k _ _ i _) = _
  rw [compositionSew_single, uncurry_apply, tensorHom_def', Category.assoc, shift_naturality]

theorem evaluate_natural (a : X ⟶ U) (b : Y ⟶ V) (f : (J).obj (U, mop V) ⟶ obj k T) :
    evaluate k T X Y ((J).map (a ×ₘ b.mop) ≫ f) = (a ⊗ₘ b) ≫ evaluate k T U V f := by
  induction f using hom_induction k T with
  | zero => simp
  | add f g hf hg => simp only [Preadditive.comp_add, map_add, hf, hg]
  | pure i x y =>
    rw [← Category.assoc, ← Functor.map_comp, evaluate_pure k T i x y,
      ← Category.assoc, tensorHom_comp_tensorHom]
    exact evaluate_pure k T i (a ≫ x) (b ≫ y)

/-- The canonical map from any pair into the diagonal object. -/
def insert (U : C) : pair k T U ⟶ obj k T :=
  (evaluate k T (Uᘁ : C) U).symm (ε_ U (Uᘁ))

@[simp]
theorem evaluate_insert (U : C) :
    evaluate k T (Uᘁ : C) U (insert k T U) = ε_ U (Uᘁ) :=
  LinearEquiv.apply_symm_apply _ _

@[simp]
theorem insert_rep (i : SimpleClass C) : insert k T i.rep = ι k T i := by
  apply (evaluate k T (i.repᘁ : C) i.rep).injective
  have h := evaluate_pure k T i (𝟙 (i.repᘁ : C)) (𝟙 i.rep)
  rw [id_tensorHom_id, Category.id_comp] at h
  change evaluate k T _ _ ((J).map (𝟙 _) ≫ _) = _ at h
  rw [evaluate_insert, eq_comm, ← h, CategoryTheory.Functor.map_id, Category.id_comp]

theorem insert_dinatural (f : U ⟶ V) :
    (J).map (fᘁ ×ₘ 𝟙 (mop U)) ≫ insert k T U =
    (J).map (𝟙 (Vᘁ : C) ×ₘ f.mop) ≫ insert k T V := by
  apply (evaluate k T (Vᘁ : C) U).injective
  change evaluate k T _ _ ((J).map (fᘁ ×ₘ (𝟙 U).mop) ≫ insert k T U) = _
  rw [evaluate_natural, evaluate_natural, evaluate_insert, evaluate_insert,
    tensorHom_id, id_tensorHom, rightAdjointMate_comp_evaluation]

/-- Resolution of the canonical map along an arbitrary finite
decomposition, without a simplicity requirement on the factors. -/
theorem insert_sum (U : C) {I : Type*} [Fintype I] (W : I → C)
    (b : ∀ i, W i ⟶ U) (a : ∀ i, U ⟶ W i) (h : ∑ i, a i ≫ b i = 𝟙 U) :
    ∑ i, (J).map ((b i)ᘁ ×ₘ (a i).mop) ≫ insert k T (W i) = insert k T U := by
  apply (evaluate k T (Uᘁ : C) U).injective
  rw [map_sum, evaluate_insert]
  simp only [evaluate_natural, evaluate_insert, tensorHom_def', Category.assoc,
    rightAdjointMate_comp_evaluation, ← whiskerLeft_comp_assoc]
  rw [← Preadditive.sum_comp, ← whiskerLeft_sum, h, whiskerLeft_id,
    Category.id_comp]

theorem dimension [T.tensor.obj.Monoidal]
    (p : PivotalStructure C) (hs : p.IsSpherical) (r : PivotalStructure E)
    (hL : ∀ (X : C) [Simple X],
      pivotalDimension k r ((J).obj (X, 𝟙_ Cᴹᵒᵖ)) = pivotalDimension k p X)
    (hR : ∀ (Y : C) [Simple Y],
      pivotalDimension k r ((J).obj (𝟙_ C, mop Y)) = pivotalDimension k p Y) :
    pivotalDimension k r (obj k T) = ∑ i : SimpleClass C, pivotalDimension k p i.rep ^ 2 := by
  rw [obj, pivotalDimension_biproduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := deligneTrace_map k T p r hL hR (𝟙 (i.repᘁ : C)) (𝟙 i.rep)
  change comparisonTrace k r.iso _ ((J).map (𝟙 ((i.repᘁ : C), mop i.rep))) = _ at h
  rw [CategoryTheory.Functor.map_id] at h
  simp only [comparisonTrace, LinearMap.comp_apply, Linear.rightComp_apply,
    Category.id_comp] at h
  change pivotalDimension k r (summand k T i) =
    pivotalDimension k p (i.repᘁ : C) * pivotalDimension k p i.rep at h
  have hd : pivotalDimension k p (i.repᘁ : C) = pivotalDimension k p i.rep :=
    congrArg (TensorCategory.unitEndEquiv (k := k) (C := C)).symm (hs i.rep).symm
  rw [h, hd, sq]

end CatLib.Frobenius.DiagonalObject
