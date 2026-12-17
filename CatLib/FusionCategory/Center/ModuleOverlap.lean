/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 12:59:49 +08:00
-/
module

public import CatLib.FusionCategory.Center.ModuleProjection
public import CatLib.FusionCategory.Center.AdjunctionMultiplicities
public import CatLib.FusionCategory.Center.Fusion
public import CatLib.FusionCategory.Center.InducedUnit
public import CatLib.TensorCategory.Module.DualCenterTensor
public import CatLib.TensorCategory.Module.GrothendieckAction

/-! # The regular-module overlap formula

For a module category `M`, let `J` be the central action on its dual.
Then `Hom(𝟙, U J I(𝟙))` is naturally the space of endomorphisms of the
identity functor on `M`. When `M` is split semisimple the dimension of
this space is its rank. Expanding `I(𝟙)` gives the overlap formula.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.ModuleProjection
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open DualModuleCategory
open scoped MonoidalLeftAction Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable (k : Type*) [Field k] [IsAlgClosed k]
    {C : Type*} [Category* C] [FusionCategory k C] [Fintype (SimpleClass C)]
    {M : Type*} [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k]

local notation "U" => centralInductionObj (C := C) k (𝟙_ C)
local notation "E" => endCounit (C := C) k (𝟙_ C)
local notation "D" => DualModuleCategory C M k
local notation "J" => centralActionObj (M := M) k (U)

variable (C) in
/-- The cofree family associated to a natural transformation, evaluated
on all the translates of an object. -/
def lift (t : 𝟭 M ⟶ 𝟭 M) (m : M) : m ⟶ (U).1 ⊙ₗ m :=
  (components k m m).symm (fun i => t.app ((i.repᘁ : C) ⊙ₗ m))

private theorem test_lift_simple (t : 𝟭 M ⟶ 𝟭 M) (m : M) (i : SimpleClass C) :
    i.rep ⊴ₗ lift k C t m ≫ test (U) E i.rep m = t.app (i.rep ⊙ₗ m) := by
  let j := fusionDualClass k i
  let e : (j.repᘁ : C) ≅ i.rep :=
    (@SimpleClass.repOfIso _ _ _ (j.repᘁ : C) (simple_rightDual k j.rep)).symm ≪≫
      eqToIso (congrArg SimpleClass.rep (fusionDualClass_involutive k i))
  have q : (j.repᘁ : C) ⊴ₗ lift k C t m ≫ test (U) E (j.repᘁ) m = t.app ((j.repᘁ : C) ⊙ₗ m) := by
    rw [← components_apply, lift, Equiv.apply_symm_apply]
  apply (cancel_epi (e.hom ⊵ₗ m)).mp
  rw [← action_exchange_assoc, test_left, ← Category.assoc, q]
  exact (t.naturality _).symm

theorem test_lift (t : 𝟭 M ⟶ 𝟭 M) (m : M) (X : C) :
    X ⊴ₗ lift k C t m ≫ test (U) E X m = t.app (X ⊙ₗ m) := by
  let : (actionRight C m).Additive := Functor.additive_of_preserves_binary_products _
  apply map_ext_simple k (actionRight C m) (X := X)
  intro i f
  change f ⊵ₗ m ≫ _ = f ⊵ₗ m ≫ _
  rw [← action_exchange_assoc, test_left, ← Category.assoc, test_lift_simple]
  exact (t.naturality _).symm

theorem lift_counit (t : 𝟭 M ⟶ 𝟭 M) (m : M) :
    lift k C t m ≫ counit (U) E m = t.app m := by
  apply (cancel_epi (λₗ[C] m).hom).mp
  rw [actionUnitIso_hom_naturality_assoc, ← test_unit, ← Category.assoc, test_lift]
  exact (t.naturality _).symm

theorem lift_naturality (t : 𝟭 M ⟶ 𝟭 M) {m n : M} (f : m ⟶ n) :
    f ≫ lift k C t n = lift k C t m ≫ (U).1 ⊴ₗ f := by
  apply (components k m n).injective
  funext i
  rw [components_apply, components_apply, actionHomRight_comp, actionHomRight_comp,
    Category.assoc, test_lift, Category.assoc, test_right, ← Category.assoc, test_lift]
  exact t.naturality _

theorem lift_compatible (t : 𝟭 M ⟶ 𝟭 M) (m : M) (X : C) :
    lift k C t (X ⊙ₗ m) = X ⊴ₗ lift k C t m ≫ (centralActionIso (U) X m).inv := by
  apply (components k _ _).injective
  funext i
  let Y := (i.repᘁ : C)
  rw [components_apply, components_apply, test_lift, actionHomRight_comp, Category.assoc]
  apply (cancel_epi (αₗ Y X m).hom).mp
  have nat : (Y ⊗ X) ⊴ₗ lift k C t m ≫ (αₗ Y X _).hom =
      (αₗ Y X m).hom ≫ Y ⊴ₗ X ⊴ₗ lift k C t m := by
    rw [tensor_actionHomRight]; simp
  rw [← reassoc_of% nat, test_tensor, ← Category.assoc, test_lift]
  exact t.naturality _

local instance (X : C) : PreservesFiniteColimits (actionLeft M X) := (actionLeft_exact X).2

/-- Lift an ordinary natural endomorphism to a module transformation. -/
def ofNatural (t : 𝟭 M ⟶ 𝟭 M) : 𝟙_ D ⟶ J :=
  (ObjectProperty.homMk (show ModuleFunctor.id C M ⟶ ModuleFunctor.centralTranslation (U) from
    ⟨⟨lift k C t, fun _ _ f => lift_naturality (C := C) k t f⟩, fun X m => by
      change 𝟙 _ ≫ lift k C t (X ⊙ₗ m) = X ⊴ₗ lift k C t m ≫ (centralActionIso (U) X m).inv
      rw [Category.id_comp, lift_compatible]⟩)).mop

/-- Forget equivariance by applying the induction counit. -/
def toNatural (f : 𝟙_ D ⟶ J) : 𝟭 M ⟶ 𝟭 M where
  app m := f.unmop.hom.hom.app m ≫ counit (U) E m
  naturality {m n} a := by
    have q : a ≫ f.unmop.hom.hom.app n = f.unmop.hom.hom.app m ≫ (U).1 ⊴ₗ a :=
      f.unmop.hom.hom.naturality a
    change a ≫ _ ≫ _ = (_ ≫ _) ≫ a
    rw [← Category.assoc, q, Category.assoc, counit_naturality, Category.assoc]

/-- Module transformations into the action of the induced unit are
exactly natural endomorphisms of the identity on the module category. -/
def naturalEquiv : (𝟙_ D ⟶ J) ≃ₗ[k] (𝟭 M ⟶ 𝟭 M) where
  toFun := toNatural k
  invFun := ofNatural k
  left_inv f := by
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    apply NatTrans.ext
    funext m
    change lift k C (toNatural k f) m = f.unmop.hom.hom.app m
    apply (components k m m).injective
    funext i
    rw [components_apply, components_apply, test_lift]
    have q := f.unmop.hom.comm (i.repᘁ) m
    change 𝟙 _ ≫ f.unmop.hom.hom.app ((i.repᘁ : C) ⊙ₗ m) =
      (i.repᘁ : C) ⊴ₗ f.unmop.hom.hom.app m ≫ (centralActionIso (U) (i.repᘁ) m).inv at q
    rw [Category.id_comp] at q
    change f.unmop.hom.hom.app _ ≫ _ = _
    rw [q, Category.assoc]
    rfl
  right_inv t := by
    apply NatTrans.ext
    funext m
    exact lift_counit (C := C) k t m
  map_add' f g := by
    apply NatTrans.ext
    funext m
    exact Preadditive.add_comp _ _ _ _ _ _
  map_smul' r f := by
    apply NatTrans.ext
    funext m
    exact Linear.smul_comp _ _ _ _ _ _

theorem overlap_finrank [Fintype (SimpleClass M)] (ss : ∀ m : M, IsFiniteSemisimple m) :
    Module.finrank k (𝟙_ D ⟶ J) = Nat.card (SimpleClass M) := by
  let e := Semisimple.componentsLinearEquiv k (split_of_isAlgClosed M k) ss (𝟭 M) (𝟭 M)
  rw [(naturalEquiv k).finrank_eq, e.finrank_eq, Module.finrank_pi_fintype]
  simp [finrank_endomorphism_simple_eq_one k, Nat.card_eq_fintype_card]

attribute [local instance] Abelian.hasFiniteBiproducts centerRigid

omit [Fintype (SimpleClass C)] in
private theorem finiteHom [Finite (SimpleClass M)] (ss : ∀ m : M, IsFiniteSemisimple m)
    (Z : Center C) : FiniteDimensional k (𝟙_ D ⟶ centralActionObj (M := M) k Z) := by
  let F : (𝟙_ D ⟶ centralActionObj (M := M) k Z) →ₗ[k] (𝟭 M ⟶ actionLeft M Z.1) :=
    { toFun f := f.unmop.hom.hom
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  let := Semisimple.finiteDimensional_natTrans k (split_of_isAlgClosed M k)
    ss (𝟭 M) (actionLeft M Z.1)
  apply FiniteDimensional.of_injective F
  intro f g h
  exact Quiver.Hom.unmop_inj (ObjectProperty.hom_ext _ (ModuleFunctor.Hom.ext h))

private theorem map_finrank {A B : Type*} [Category* A] [Abelian A] [Linear k A]
    [LocallyFinite k A] [Category* B] [Preadditive B] [Linear k B] [Fintype (SimpleClass A)]
    (F : A ⥤ B) [F.Additive] (Z : B)
    (finite : ∀ b : SimpleClass A, FiniteDimensional k (Z ⟶ F.obj b.rep))
    (X : A) (ss : IsFiniteSemisimple X) :
    Module.finrank k (Z ⟶ F.obj X) =
      ∑ b : SimpleClass A, Module.finrank k (b.rep ⟶ X) * Module.finrank k (Z ⟶ F.obj b.rep) := by
  obtain ⟨n, v, ⟨e⟩⟩ := ss.exists_rep_decomposition
  let V := fun i => (v i).rep
  have counts (b : SimpleClass A) : Module.finrank k (b.rep ⟶ X) =
      ∑ j, if b = v j then 1 else 0 := by
    simpa only [Functor.id_obj,simpleClass_hom_finrank] using
      hom_finrank_map_of_decomposition k e (𝟭 A) b.rep
  let q : (Z ⟶ F.obj (⨁ V)) ≃ₗ[k] (∀ i, Z ⟶ F.obj (V i)) := {
    toFun f i := f ≫ F.map (biproduct.π V i)
    invFun f := ∑ i, f i ≫ F.map (biproduct.ι V i)
    left_inv f := by
      simp only [Category.assoc, ← F.map_comp, ← Preadditive.comp_sum, ← F.map_sum,
        biproduct.total, F.map_id, Category.comp_id]
    right_inv f := by
      funext i
      dsimp only
      rw [Preadditive.sum_comp, Finset.sum_eq_single i]
      · rw [Category.assoc, ← F.map_comp, biproduct.ι_π_self, F.map_id, Category.comp_id]
      · intro j _ h
        rw [Category.assoc, ← F.map_comp, biproduct.ι_π_ne _ h, F.map_zero, comp_zero]
      · simp
    map_add' _ _ := by ext; simp
    map_smul' _ _ := by ext; simp }
  let (j : Fin n) : FiniteDimensional k (Z ⟶ F.obj (V j)) := finite (v j)
  rw [((Linear.homCongr k (Iso.refl Z) (F.mapIso e)).trans q).finrank_eq,
    Module.finrank_pi_fintype]
  simp_rw [counts, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul, V]

omit [Fintype (SimpleClass C)] in
/-- The overlap of the regular and module vacuum columns is the rank
of the module category. No indecomposability or Morita witness is needed. -/
theorem regular_overlap [CharZero k] [Finite (SimpleClass M)]
    [Fintype (SimpleClass (Center C))] (ss : ∀ m : M, IsFiniteSemisimple m) :
    ∑ b : SimpleClass (Center C), Module.finrank k (𝟙_ C ⟶ b.rep.1) *
      Module.finrank k (𝟙_ D ⟶ centralActionObj (M := M) k b.rep) =
      Nat.card (SimpleClass M) := by
  let := SimpleClass.fintype k C
  let := Fintype.ofFinite (SimpleClass M)
  let := fusionCategory_center k C
  let (m : M) : (actionRight C m).Additive := Functor.additive_of_preserves_binary_products _
  let F := centerAction C M k ⋙ Center.forget D
  have q := map_finrank k F (𝟙_ D) (fun b => finiteHom k ss b.rep)
    (U) (IsMultifusionCategory.semisimple (k := k) _)
  refine Eq.trans ?_ (q.symm.trans (overlap_finrank k ss))
  refine Finset.sum_congr rfl fun b _ => congrArg (· * _) ?_
  let := FusionCategory.simpleUnit (C := C) k
  exact (simple_hom_finrank_swap k (𝟙_ C) b.rep.1).trans
    (adjointHomLinearEquiv k (inductionAdjunction (C := C) k).2 b.rep (𝟙_ C)).finrank_eq.symm

end CatLib.FusionCenter.ModuleProjection
