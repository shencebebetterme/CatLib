/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 00:17:16 +08:00
-/
module

public import CatLib.FusionCategory.BraidedOperator.Commuting
public import CatLib.TensorCategory.Module.InternalHomDuality
public import CatLib.TensorCategory.Module.InternalEnd
public import CatLib.TensorCategory.Module.BalancedDuality

/-! # Passing an operator through a braid

An operator on `V ⊗ N` has coefficients acting on `N`. They braid
commute if the operators acting on two copies of `V` commute after
moving one copy across the other.
-/

@[expose] public section
noncomputable section
namespace CatLib.BraidedOperator
open CategoryTheory MonoidalCategory BraidedCategory MonObj Limits
set_option backward.isDefEq.respectTransparency false

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
    {V W X Y Z M N : C}

def cross (X Y N : C) : X ⊗ Y ⊗ N ≅ Y ⊗ X ⊗ N :=
  (α_ X Y N).symm ≪≫ whiskerRightIso (β_ X Y) N ≪≫ α_ Y X N

@[reassoc] theorem cross_right (V : C) (f : X ⟶ Y) (N : C) :
    V ◁ f ▷ N ≫ (cross V Y N).hom = (cross V X N).hom ≫ f ▷ (V ⊗ N) := by
  simp only [cross, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    braiding_naturality_right, comp_whiskerRight, Category.assoc, associator_naturality_left]

@[reassoc] theorem cross_left (f : X ⟶ Y) (V N : C) :
    f ▷ (V ⊗ N) ≫ (cross Y V N).hom = (cross X V N).hom ≫ V ◁ (f ▷ N) := by
  simp only [cross, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc]
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc,
    braiding_naturality_left, comp_whiskerRight, Category.assoc, associator_naturality_middle]

@[reassoc] theorem cross_last (V W : C) (f : M ⟶ N) :
    V ◁ W ◁ f ≫ (cross V W N).hom = (cross V W M).hom ≫ W ◁ V ◁ f := by
  simp only [cross, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, associator_naturality_right]

@[reassoc] theorem cross_tensor (V W X N : C) :
    V ◁ (α_ W X N).inv ≫ (cross V (W ⊗ X) N).hom =
    (cross V W (X ⊗ N)).hom ≫ W ◁ (cross V X N).hom ≫ (α_ W X (V ⊗ N)).inv := by
  simp only [cross, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    braiding_tensor_right_hom, comp_whiskerRight, whiskerLeft_comp]
  monoidal

@[reassoc] theorem cross_tensor_left (V W X N : C) :
    (α_ V W (X ⊗ N)).inv ≫ (cross (V ⊗ W) X N).hom =
    V ◁ (cross W X N).hom ≫ (cross V X (W ⊗ N)).hom ≫ X ◁ (α_ V W N).inv := by
  simp only [cross, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    braiding_tensor_left_hom, comp_whiskerRight, whiskerLeft_comp]
  monoidal

open RestrictedTensor
variable [RightRigidCategory C]

omit [BraidedCategory C] in
def put (V : C) (N : C) :
    V ⊗ N ⟶ V ⊗ (Vᘁ ⊗ V) ⊗ N :=
  insertDual V V ▷ N ≫ (α_ _ _ _).hom

local notation "U" => (Vᘁ ⊗ V)

omit [BraidedCategory C] in
@[reassoc] theorem put_nat (f : M ⟶ N) :
    put V M ≫ V ◁ U ◁ f = V ◁ f ≫ put V N := by
  simp only [put, Category.assoc, ← associator_naturality_right, whisker_exchange_assoc]

omit [BraidedCategory C] in
theorem put_inj {f g : U ⊗ N ⟶ M} (h : put V N ≫ V ◁ f = put V N ≫ V ◁ g) :
    f = g := by
  have w (a : U ⊗ N ⟶ M) : bend V N V M (put V N ≫ V ◁ a) = a := by
    rw [put, Category.assoc, ← tensorHom_id, ← id_tensorHom, bend_contract, insertDual,
      Equiv.symm_apply_apply, id_whiskerRight, Category.id_comp]
  exact (w f).symm.trans ((congrArg (bend V N V M) h).trans (w g))

omit [BraidedCategory C] in
@[reassoc] theorem put_bend (t : V ⊗ N ⟶ V ⊗ M) :
    put V N ≫ V ◁ bend V N V M t = t := by
  rw [put, Category.assoc, ← tensorHom_id, ← id_tensorHom, contract_bend]

@[reassoc] theorem put_swap (X N : C) :
    put V (X ⊗ N) ≫ V ◁ (cross U X N).hom ≫ (cross V X (U ⊗ N)).hom =
      (cross V X N).hom ≫ X ◁ put V N := by
  rw [put, put, whiskerLeft_comp, Category.assoc, ← cross_left_assoc,
    ← cancel_mono (X ◁ (α_ V U N).inv)]
  simp only [Category.assoc, ← cross_tensor_left, Iso.hom_inv_id, ← whiskerLeft_comp, whiskerLeft_id,
    Category.comp_id, Iso.hom_inv_id_assoc]

@[reassoc] theorem swap_put (X N : C) :
    X ◁ put V N ≫ (cross X V (U ⊗ N)).hom ≫ V ◁ (cross X U N).hom =
      (cross X V N).hom ≫ put V (X ⊗ N) := by
  rw [put, put, whiskerLeft_comp, Category.assoc, ← cancel_mono (α_ V U (X ⊗ N)).inv]
  simp only [Category.assoc, ← cross_tensor, Iso.hom_inv_id, Category.comp_id]
  rw [← whiskerLeft_comp_assoc X (α_ V U N).hom, Iso.hom_inv_id, whiskerLeft_id,
    Category.id_comp, cross_right]

def first (t : V ⊗ N ⟶ V ⊗ N) (X : C) :=
  (cross V X N).hom ≫ X ◁ t ≫ (cross V X N).inv

private theorem slide1 (t : V ⊗ N ⟶ V ⊗ N)
    (h : V ◁ t ≫ first t V = first t V ≫ V ◁ t) :
    U ◁ t ≫ (cross V U N).inv ≫ V ◁ bend V N V N t =
      (cross V U N).inv ≫ V ◁ bend V N V N t ≫ t := by
  have key : put V (V ⊗ N) ≫ V ◁ (cross V U N).inv ≫ V ◁ V ◁ bend V N V N t =
      (cross V V N).inv ≫ V ◁ t ≫ (cross V V N).hom := by
    apply (cancel_epi (cross V V N).hom).mp
    rw [← swap_put_assoc, ← whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id, Category.id_comp,
      ← cross_last, ← Category.assoc, ← whiskerLeft_comp, put_bend, Iso.hom_inv_id_assoc]
  apply put_inj
  simp only [whiskerLeft_comp, put_nat_assoc, key]
  conv => rhs; rw [← Category.assoc _ _ (_ ≫ _), ← Category.assoc, Category.assoc (put V _) _ (V ◁ V ◁ _), key]
  unfold first at h
  apply (cancel_epi (cross V V N).hom).mp
  apply (cancel_mono (cross V V N).inv).mp
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  simpa only [Category.assoc] using h.symm

theorem commute_bend (t : V ⊗ N ⟶ V ⊗ N)
    (h : V ◁ t ≫ first t V = first t V ≫ V ◁ t) :
    U ◁ bend V N V N t ≫ bend V N V N t =
      (cross U U N).hom ≫ U ◁ bend V N V N t ≫ bend V N V N t := by
  let f := bend V N V N t
  have w : (cross V U N).inv ≫ V ◁ f ≫ t =
      U ◁ t ≫ (cross V U N).inv ≫ V ◁ f := (slide1 t h).symm
  apply put_inj
  apply (cancel_epi (cross V U N).inv).mp
  have e : put V (U ⊗ N) ≫ V ◁ (cross U U N).hom =
      (cross V U N).hom ≫ U ◁ put V N ≫ (cross V U (U ⊗ N)).inv := by
    rw [← Category.assoc, ← put_swap, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have n : (cross V U (U ⊗ N)).inv ≫ V ◁ U ◁ f = U ◁ V ◁ f ≫ (cross V U N).inv := by
    rw [← cancel_epi (cross V U _).hom, Iso.hom_inv_id_assoc, ← cross_last_assoc,
      Iso.hom_inv_id, Category.comp_id]
  simp only [whiskerLeft_comp, put_nat_assoc, put_bend]
  rw [← Category.assoc (put V _), e, Category.assoc, Iso.inv_hom_id_assoc,
    Category.assoc, ← Category.assoc _ (V ◁ U ◁ f), n, Category.assoc,
    ← whiskerLeft_comp_assoc U (put V N), put_bend]
  exact w

section
open ModuleInternalHom
variable (N)
abbrev matrixAlgebra := (regular N N).endAlgebra
variable {N}
omit [BraidedCategory C] in
def entry (t : V ⊗ N ⟶ V ⊗ N) : U ⟶ (matrixAlgebra N).X :=
  (regular N N).homEquiv.symm (bend V N V N t)

def ev (N : C) : (matrixAlgebra N).X ⊗ N ⟶ N := (regular N N).eval

omit [BraidedCategory C] in
theorem eval_hom (x : X ⟶ (matrixAlgebra N).X) :
    (regular N N).homEquiv x = x ▷ N ≫ ev N := (regular N N).homEquiv_eq x

omit [BraidedCategory C] in
theorem eval_mul (N : C) :
    μ[(matrixAlgebra N).X] ▷ N ≫ ev N =
    (α_ (matrixAlgebra N).X (matrixAlgebra N).X N).hom ≫ (matrixAlgebra N).X ◁ ev N ≫ ev N :=
  composition_eval (regular N N) (regular N N) (regular N N)

omit [BraidedCategory C] in
theorem eval_entry (t : V ⊗ N ⟶ V ⊗ N) :
    entry t ▷ N ≫ ev N = bend V N V N t :=
  (eval_hom (entry t)).symm.trans ((regular N N).homEquiv.apply_symm_apply _)

theorem comm_entry (t : V ⊗ N ⟶ V ⊗ N)
    (h : V ◁ t ≫ first t V = first t V ≫ V ◁ t) : Comm (entry t) (entry t) := by
  let a := entry t
  let f := bend V N V N t
  have ef : a ▷ N ≫ ev N = f := eval_entry t
  have ep : prod a a ▷ N ≫ ev N = (α_ U U N).hom ≫ U ◁ f ≫ f := by
    rw [prod, comp_whiskerRight, Category.assoc, eval_mul, ← tensorHom_id (a ⊗ₘ a),
      associator_naturality_assoc, tensorHom_id, tensorHom_def', Category.assoc,
      ← whisker_exchange_assoc, ef, ← whiskerLeft_comp_assoc, ef]
  unfold Comm
  apply (regular N N).homEquiv.injective
  rw [eval_hom, eval_hom, comp_whiskerRight (β_ U U).hom, Category.assoc, ep]
  have w := commute_bend t h
  simp only [cross, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc] at w
  exact (congrArg ((α_ U U N).hom ≫ ·) w).trans (by rw [Iso.hom_inv_id_assoc])
end

end CatLib.BraidedOperator
