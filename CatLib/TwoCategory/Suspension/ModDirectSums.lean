/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TwoCategory.Sums.Binary
public import CatLib.CategoryTheory.Semisimple.Product
public import CatLib.TensorCategory.Functor.Equivalence.Laws
public import CatLib.CategoryTheory.Semisimple.Abelian.Indecomposable
public import CatLib.CategoryTheory.Semisimple.Abelian.Fusion
public import CatLib.CategoryTheory.Semisimple.Exact
public import CatLib.CategoryTheory.Bicategory.Linear.Additive
public import CatLib.TwoCategory.Suspension.ModLinear
public import CatLib.TensorCategory.TrivialAction
public import CatLib.TensorCategory.Module.ProductFunctors
public import CatLib.TensorCategory.ZeroCat

@[expose] public section
open CatLib
/-!
# Direct sums of finite semisimple module categories

The product of two finite semisimple module categories, acted on coordinatewise, is their direct
sum in the bicategory of finite semisimple module categories, and the zero category is a zero
object there.

* `CategoryTheory.SemisimpleModuleCat.prodObj`: the product.
* `CategoryTheory.SemisimpleModuleCat.binaryDirectSum`: it is a direct sum.
* `CategoryTheory.SemisimpleModuleCat.hasFiniteSums`: the bicategory has finite direct
  sums, granted local linearity and biproducts of module functors.
-/

universe v u w v₁ u₁

open CategoryTheory Limits MonoidalCategory MonoidalRightAction Bicategory
open scoped MonoidalRightAction
open MonoidalOpposite
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction

namespace CategoryTheory.SemisimpleModuleCat

variable {k : Type w} [Field k] {A : Type u₁} [Category.{v₁} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
  (M N : SemisimpleModuleCat.{v, u} k A)

open scoped CatLib.AbelianProduct

/-- The coordinatewise action on the product of two module categories. -/
@[reducible]
def prodAction : MonoidalRightAction A (M.carrier × N.carrier) :=
  ModuleDirectSum.rightAction

attribute [local instance] prodAction

/-- A finite semisimple module category has a zero object. -/
theorem hasZeroObject_carrier : Limits.HasZeroObject M.carrier := by
  let a : Abelian M.carrier := CatLib.AdmitsLocallyFinite.toAbelian k M.carrier
  infer_instance

/-- The product of two finite semisimple module categories. -/
abbrev prodObj : SemisimpleModuleCat.{v, u} k A where
  carrier := M.carrier × N.carrier
  isFiniteAbelian := ((Linear.IsFiniteSemisimple.of_admits k M.carrier).prod
    (Linear.IsFiniteSemisimple.of_admits k N.carrier)).admitsFiniteAbelian
  isSemisimple := ((Linear.IsFiniteSemisimple.of_admits k M.carrier).prod
    (Linear.IsFiniteSemisimple.of_admits k N.carrier)).toHasSimpleBiproducts
  isLinearRightAction :=
    { add_actionHomLeft := fun f g a => Prod.ext
        (IsLinearRightAction.add_actionHomLeft (k := k) f.1 g.1 a)
        (IsLinearRightAction.add_actionHomLeft (k := k) f.2 g.2 a)
      smul_actionHomLeft := fun c _ _ f a => Prod.ext
        (IsLinearRightAction.smul_actionHomLeft c f.1 a)
        (IsLinearRightAction.smul_actionHomLeft c f.2 a)
      actionHomRight_add := fun X _ _ f g => Prod.ext
        (IsLinearRightAction.actionHomRight_add (k := k) X.1 f g)
        (IsLinearRightAction.actionHomRight_add (k := k) X.2 f g)
      actionHomRight_smul := fun c X _ _ f => Prod.ext
        (IsLinearRightAction.actionHomRight_smul c X.1 f)
        (IsLinearRightAction.actionHomRight_smul c X.2 f) }

/-- The action carries zero objects to zero objects. -/
theorem isZero_actionObj {M : SemisimpleModuleCat.{v, u} k A} {X : M.carrier} (h : IsZero X)
    (a : A) : IsZero (X ⊙ᵣ a) := by
  refine (IsZero.iff_id_eq_zero _).2 ?_
  have h0 : (0 : X ⟶ X) ⊵ᵣ a = 0 := by
    simpa using IsLinearRightAction.smul_actionHomLeft (k := k) (A := A) (0 : k) (0 : X ⟶ X) a
  rw [← MonoidalRightAction.id_actionHomLeft a X, h.eq_of_src (𝟙 X) 0, h0]

attribute [local instance] HasZeroObject.zero'

/-- The zero module functor between two finite semisimple module categories. -/
noncomputable def zeroModuleFunctor : ModuleFunctor Aᴹᵒᵖ M.carrier N.carrier :=
  haveI := hasZeroObject_carrier N
  ModuleDirectSum.ofZero
    { obj := fun _ => (0 : N.carrier)
      map := fun _ => 0
      map_id := fun _ => (isZero_zero N.carrier).eq_of_src _ _
      map_comp := fun _ _ => (isZero_zero N.carrier).eq_of_src _ _ }
    (fun _ => isZero_zero _) (fun c _ => isZero_actionObj (M := N) (isZero_zero _) c.unmop)

/-- The inclusion of the first factor, as a functor. -/
noncomputable def inlFunctor : M.carrier ⥤ (prodObj M N).carrier :=
  (𝟭 M.carrier).prod' (zeroModuleFunctor M N).toFunctor

/-- The inclusion of the first factor commutes with the actions. -/
noncomputable instance inlRightLinear : (inlFunctor M N).RightLinear A :=
  (ModuleDirectSum.pair (ModuleFunctor.id Aᴹᵒᵖ M.carrier)
    (zeroModuleFunctor M N)).toRightLinear

/-- The inclusion of the second factor, as a functor. -/
noncomputable def inrFunctor : N.carrier ⥤ (prodObj M N).carrier :=
  (zeroModuleFunctor N M).toFunctor.prod' (𝟭 N.carrier)

/-- The inclusion of the second factor commutes with the actions. -/
noncomputable instance inrRightLinear : (inrFunctor M N).RightLinear A :=
  (ModuleDirectSum.pair (zeroModuleFunctor N M)
    (ModuleFunctor.id Aᴹᵒᵖ N.carrier)).toRightLinear

/-- A module functor between finite semisimple module categories is right exact as soon as it is
additive. -/
theorem preservesFiniteColimits_of_additive (F : M.carrier ⥤ N.carrier) [F.Additive] :
    PreservesFiniteColimits F :=
  (AdmitsLocallyFinite.exact_of_semisimple k F).2

/-- The inclusion of the first factor. -/
noncomputable def inl : M ⟶ prodObj M N :=
  haveI := hasZeroObject_carrier N
  haveI : (inlFunctor M N).Additive :=
    ⟨Prod.ext rfl ((isZero_zero N.carrier).eq_of_src _ _)⟩
  haveI : (inlFunctor M N).Linear k :=
    ⟨fun _ _ => Prod.ext rfl ((isZero_zero N.carrier).eq_of_src _ _)⟩
  ofLinear (inlFunctor M N)

/-- The inclusion of the second factor. -/
noncomputable def inr : N ⟶ prodObj M N :=
  haveI := hasZeroObject_carrier M
  haveI : (inrFunctor M N).Additive :=
    ⟨Prod.ext ((isZero_zero M.carrier).eq_of_src _ _) rfl⟩
  haveI : (inrFunctor M N).Linear k :=
    ⟨fun _ _ => Prod.ext ((isZero_zero M.carrier).eq_of_src _ _) rfl⟩
  ofLinear (inrFunctor M N)

/-- The projection to the first factor commutes with the actions. -/
noncomputable instance fstRightLinear : (CategoryTheory.Prod.fst M.carrier N.carrier).RightLinear A :=
  (ModuleDirectSum.fst Aᴹᵒᵖ M.carrier N.carrier).toRightLinear

/-- The projection to the second factor commutes with the actions. -/
noncomputable instance sndRightLinear : (CategoryTheory.Prod.snd M.carrier N.carrier).RightLinear A :=
  (ModuleDirectSum.snd Aᴹᵒᵖ M.carrier N.carrier).toRightLinear

/-- The projection to the first factor. -/
noncomputable def fst : prodObj M N ⟶ M :=
  haveI : (CategoryTheory.Prod.fst M.carrier N.carrier).Additive := ⟨rfl⟩
  haveI : (CategoryTheory.Prod.fst M.carrier N.carrier).Linear k := ⟨fun _ _ => rfl⟩
  ofLinear (CategoryTheory.Prod.fst M.carrier N.carrier)

/-- The projection to the second factor. -/
noncomputable def snd : prodObj M N ⟶ N :=
  haveI : (CategoryTheory.Prod.snd M.carrier N.carrier).Additive := ⟨rfl⟩
  haveI : (CategoryTheory.Prod.snd M.carrier N.carrier).Linear k := ⟨fun _ _ => rfl⟩
  ofLinear (CategoryTheory.Prod.snd M.carrier N.carrier)

/-- A module functor all whose values are zero objects is a zero 1-morphism. -/
theorem isZero_of_forall_isZero {M N : SemisimpleModuleCat.{v, u} k A} (F : M ⟶ N)
    (h : ∀ X, IsZero (F.functor.obj X)) : IsZero F :=
  (IsZero.iff_id_eq_zero F).2 (hom₂_ext fun X => (h X).eq_of_src _ _)

/-- The identity functor of the product between the two composites of a projection and an
inclusion. -/
noncomputable def idBicone : BinaryBicone (fst M N ≫ inl M N) (snd M N ≫ inr M N) :=
  haveI := hasZeroObject_carrier M
  haveI := hasZeroObject_carrier N
  { pt := 𝟙 (prodObj M N)
    fst := RightModuleFunctor.homMk
      { app := fun X => ((𝟙 X.1, 0) : X ⟶ (X.1, (0 : N.carrier)))
        naturality := fun _ _ _ => Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
          (comp_zero.trans zero_comp.symm) } (fun _ _ => Prod.ext
        (by
          change 𝟙 _ ⊵ᵣ _ ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
          simp)
        ((isZero_zero N.carrier).eq_of_tgt _ _))
    snd := RightModuleFunctor.homMk
      { app := fun X => ((0, 𝟙 X.2) : X ⟶ ((0 : M.carrier), X.2))
        naturality := fun _ _ _ => Prod.ext (comp_zero.trans zero_comp.symm)
          ((Category.comp_id _).trans (Category.id_comp _).symm) } (fun _ _ => Prod.ext
        ((isZero_zero M.carrier).eq_of_tgt _ _)
        (by
          change 𝟙 _ ⊵ᵣ _ ≫ 𝟙 _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _
          simp))
    inl := RightModuleFunctor.homMk
      { app := fun X => ((𝟙 X.1, 0) : (X.1, (0 : N.carrier)) ⟶ X)
        naturality := fun _ _ _ => Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
          (zero_comp.trans zero_comp.symm) } (fun _ _ => Prod.ext
        (by
          change 𝟙 _ ⊵ᵣ _ ≫ 𝟙 _ = (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _
          simp)
        ((isZero_actionObj (isZero_zero N.carrier) _).eq_of_src _ _))
    inr := RightModuleFunctor.homMk (F := snd M N ≫ inr M N) (G := 𝟙 (prodObj M N))
      { app := fun X => ((0, 𝟙 X.2) : ((0 : M.carrier), X.2) ⟶ X)
        naturality := fun _ _ _ => Prod.ext (zero_comp.trans zero_comp.symm)
          ((Category.comp_id _).trans (Category.id_comp _).symm) } (fun X a => Prod.ext
        ((isZero_actionObj (M := M) (isZero_zero M.carrier) a).eq_of_src _ _)
        (by
          change 𝟙 X.2 ⊵ᵣ a ≫ 𝟙 _ = (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _
          simp))
    inl_fst := hom₂_ext fun _ => Prod.ext (Category.comp_id _) ((isZero_zero _).eq_of_src _ _)
    inl_snd := hom₂_ext fun _ => Prod.ext comp_zero zero_comp
    inr_fst := hom₂_ext fun _ => Prod.ext zero_comp comp_zero
    inr_snd := hom₂_ext fun _ => Prod.ext ((isZero_zero _).eq_of_src _ _) (Category.comp_id _) }

/-- The product is a direct sum in the bicategory of finite semisimple module categories. -/
noncomputable def binaryDirectSum
    [∀ X Y : SemisimpleModuleCat.{v, u} k A, HasFiniteBiproducts (X ⟶ Y)] :
    CatLib.TwoCategory.DirectSum ![M, N] (prodObj M N) := by
  haveI := hasZeroObject_carrier M
  haveI := hasZeroObject_carrier N
  haveI := locallyLinear (k := k) (A := A)
  let b := idBicone M N
  refine CatLib.TwoCategory.DirectSum.binary (fst M N) (snd M N) (inl M N) (inr M N)
    (RightModuleFunctor.isoMk (Iso.refl _) fun m a => ?_)
    (RightModuleFunctor.isoMk (Iso.refl _) fun m a => ?_)
    (isZero_of_forall_isZero _ fun _ => isZero_zero _)
    (isZero_of_forall_isZero _ fun _ => isZero_zero _) b.fst b.snd b.inl b.inr ?_
  · change 𝟙 _ ⊵ᵣ a ≫ 𝟙 _ = (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _
    simp
  · change 𝟙 _ ⊵ᵣ a ≫ 𝟙 _ = (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _
    simp
  · refine hom₂_ext fun X => Prod.ext ?_ ?_
    · change 𝟙 X.1 ≫ 𝟙 X.1 + (0 : X.1 ⟶ (0 : M.carrier)) ≫ (0 : (0 : M.carrier) ⟶ X.1) = 𝟙 X.1
      rw [Category.comp_id, comp_zero, add_zero]
    · change (0 : X.2 ⟶ (0 : N.carrier)) ≫ (0 : (0 : N.carrier) ⟶ X.2) + 𝟙 X.2 ≫ 𝟙 X.2 = 𝟙 X.2
      rw [Category.comp_id, comp_zero, zero_add]

variable (k A) in
/-- The zero category as a module category. -/
noncomputable abbrev zeroObj : SemisimpleModuleCat.{v, u} k A where
  carrier := CatLib.TensorCategory.ZeroCat.{v, u}
  action := CatLib.TensorCategory.trivialRightAction A CatLib.TensorCategory.ZeroCat.{v, u}
  isSemisimple := ⟨fun X => ⟨0, fun i => i.elim0, Bicone.mk X (fun i => i.elim0) (fun i => i.elim0)
    fun i => i.elim0, fun i => i.elim0, ⟨isBilimitOfTotal _ (Subsingleton.elim _ _)⟩, ⟨Iso.refl X⟩⟩⟩
  isLinearRightAction :=
    letI := CatLib.TensorCategory.trivialRightAction A CatLib.TensorCategory.ZeroCat.{v, u}
    ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ _ _ _ _ => Subsingleton.elim _ _,
      fun _ _ _ _ _ => Subsingleton.elim _ _, fun _ _ _ _ _ => Subsingleton.elim _ _⟩

variable (k A) in
/-- The bicategory of finite semisimple module categories has a zero object and direct sums,
its categories of 1-morphisms having finite biproducts. -/
theorem hasFiniteSums
    (hbi : ∀ M N : SemisimpleModuleCat.{v, u} k A, HasFiniteBiproducts (M ⟶ N)) :
    CatLib.TwoCategory.HasFiniteSums (SemisimpleModuleCat.{v, u} k A) := by
  have := locallyLinear (k := k) (A := A)
  exact .of_zero_binary
    ⟨zeroObj k A, isZero_of_forall_isZero _ fun X => CatLib.TensorCategory.ZeroCat.isZero X⟩
    (fun M N => ⟨_, ⟨(binaryDirectSum M N).toProductCone⟩⟩)

end CategoryTheory.SemisimpleModuleCat
