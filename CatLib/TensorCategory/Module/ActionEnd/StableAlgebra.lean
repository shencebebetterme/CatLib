/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 14:02:36 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.StableReflector
public import CatLib.TensorCategory.Module.ActionEnd.Order

/-! # Forgetting the half-braiding of the end over a module subcategory -/

@[expose] public section
noncomputable section
namespace CatLib.ActionEnd
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits Category
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open MonoidalOpposite DualModuleCategory
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear
attribute [local instance] endofunctorMonoidalCategory

universe v
variable (k : Type*) [Field k] {M : Type*} [Category.{v} M] [Abelian M] [Linear k M]
    [FiniteAbelianCategory k M]
variable (P : ObjectProperty M) [P.ContainsZero] [P.IsClosedUnderSubobjects]
    [P.IsClosedUnderQuotients] [P.IsClosedUnderFiniteProducts]
variable {C : Type*} [Category.{v} C] [FiniteTensorCategory k C]
    [MonoidalLeftAction C M] [LinearModuleCategory C M k]
variable (stable : ∀ (X : C) (m : M), P m → P (X ⊙ₗ m))
local notation "T" => tau k P
local notation "D" => DualModuleCategory C M k

attribute [local instance] actionLeft_preservesFiniteColimits additiveRight
local notation "J" => centerAction (C := C) (M := M) (k := k)
local notation "E" => subcategoryAlgebra k P stable
local notation "L" => curriedActionMop C M
local notation "b" => liftAdj k C M
local notation "a" => adj k C M

theorem lift_counit (F : DualModuleCategory C M k) :
    ((b).counit.app F).unmop.hom.hom =
      ((a).counit.app ((forgetModule k C M).obj F)).hom := by
  let W := (crossings k C M).obj F
  let u := (RelativeCenter.liftRight (rawAdj k C M)).2
  have e := u.map_restrictFullyFaithful_counit_app
    (Functor.FullyFaithful.id _) (Functor.FullyFaithful.ofFullyFaithful (crossings k C M))
    («L» := (J) ⋙ Center.forget (D)) (R := lift k C M)
    (actionComparison k C M) (Iso.refl _) F
  simp only [Iso.refl_inv, NatTrans.id_app] at e
  erw [CategoryTheory.Functor.map_id,id_comp] at e
  have j := congrArg (fun f => f.f.unmop) e
  change _ = 𝟙 _ ≫ (u.counit.app W).f.unmop at j
  rw [id_comp] at j
  have i := congrArg Quiver.Hom.unmop (RelativeCenter.liftRight_counit (rawAdj k C M) W)
  refine (j.trans i).trans ?_
  let := raw_leftAdjoint k C M
  let t := Adjunction.ofIsLeftAdjoint (curriedAction C M)
  have p := t.map_restrictFullyFaithful_counit_app
    (Functor.FullyFaithful.id C) (rightExactLinear k M M).fullyFaithfulι
    («L» := action k C M) (R := right k C M) (Iso.refl _) (Iso.refl _) ((forgetModule k C M).obj F)
  change ((t.comp (unmopEquiv _).symm.toAdjunction).counit.app _).unmop = _
  rw [Adjunction.comp_counit_app]
  change t.counit.app F.unmop.obj.toFunctor ≫ 𝟙 _ = _
  simp only [Iso.refl_inv, NatTrans.id_app] at p
  erw [(curriedAction C M).map_id, id_comp, id_comp] at p
  rw [comp_id]
  exact p.symm

open MonObj
local notation "Q" => quotientMon k P stable

omit [LinearModuleCategory C M k] in
theorem forget_mul :
    (forgetModule k C M).map μ[(Q).X] = μ[T] := by
  apply (cancel_epi (quotient k P ▷ (T))).mp
  change (forgetModule k C M).map (η[(Q).X] ▷ (Q).X) ≫ _ = η[T] ▷ (T) ≫ _
  erw [← Functor.map_comp, MonObj.one_mul,MonObj.one_mul]
  apply ObjectProperty.hom_ext
  apply NatTrans.ext
  funext X
  change 𝟙 _ = _
  symm
  change (𝟙 ((T).obj.obj X) ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _
  simp

theorem reduction_central :
    ((lift k C M).map (moduleQuotient k P stable)).f = reduction k C P := by
  have e := (liftUnderlying k C M).hom.naturality (moduleQuotient k P stable)
  change _ ≫ 𝟙 _ = 𝟙 _ ≫ _ at e
  rw [comp_id,id_comp] at e
  exact e


local notation "A" => subcategoryEnd k C P
local notation "V" => forgetModule k C M
local notation "F" => action k C M

theorem forget_counit :
    (V).map ((b).counit.app (Q).X) = (a).counit.app (T) :=
  ObjectProperty.hom_ext _ (lift_counit k (Q).X)

theorem multiplication :
    (μ[(E).X]).f = μ[(A).X] := by
  let X := (A).X
  let m := (μ[(E).X]).f
  let e := (b).counit.app (Q).X
  let f := (a).counit.app (T)
  let t := Functor.LaxMonoidal.μ (F) X X
  have he : (V).map e = f := forget_counit k P stable
  have r : (V).map (e ⊗ₘ e) = f ⊗ₘ f := by
    rw [← he,MonoidalCategory.tensorHom_def,MonoidalCategory.tensorHom_def,Functor.map_comp]
    rfl
  have eq := congrArg (V).map (induced_mul_counit (b) (Q))
  simp only [Functor.map_comp] at eq
  have wt : (V).map (Functor.LaxMonoidal.μ ((J) ⋙ Center.forget (D)) (E).X (E).X) = t := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext x
    change 𝟙 _ ≫ (αₗ X X x).inv = _
    let Y := mop (actionLeft M X)
    change 𝟙 _ ≫ (αₗ X X x).inv =
      (𝟙 (Y ⊗ Y) ≫ 𝟙 _ ≫ (𝟙 Y ⊗ₘ 𝟙 Y)).unmop.app x ≫ (αₗ X X x).inv
    rw [id_tensorHom_id,id_comp,id_comp,id_comp]
    exact (id_comp _).symm
  erw [wt] at eq
  change t ≫ (F).map m ≫ (V).map e = (V).map (e ⊗ₘ e) ≫ (V).map μ[(Q).X] at eq
  rw [he,r,forget_mul] at eq
  apply ((a).homEquiv _ _).symm.injective
  apply (cancel_epi t).mp
  exact eq.trans (induced_mul_counit (a) (Mon.mk (T))).symm

theorem induced_one_counit {B N : Type*} [Category* B] [Category* N] [MonoidalCategory B]
    [MonoidalCategory N] {G : B ⥤ N} [G.Monoidal] {I : N ⥤ B} (j : G ⊣ I) (W : Mon N) :
    G.map η[(induced j W).X] ≫ j.counit.app W.X = Functor.OplaxMonoidal.η G ≫ η[W.X] := by
  change G.map (j.homEquiv _ _ (Functor.OplaxMonoidal.η G) ≫ I.map η[W.X]) ≫ _ = _
  rw [← Adjunction.homEquiv_naturality_right]
  exact (j.homEquiv _ _).symm_apply_apply _

theorem unit :
    (η[(E).X]).f = η[(A).X] := by
  have eq := congrArg (V).map (induced_one_counit (b) (Q))
  simp only [Functor.map_comp] at eq
  rw [forget_counit] at eq
  apply ((a).homEquiv _ _).symm.injective
  refine eq.trans (Eq.trans ?_ (induced_one_counit (a) (Mon.mk (T))).symm)
  have h : (V).map (Functor.OplaxMonoidal.η ((J) ⋙ Center.forget (D))) =
      Functor.OplaxMonoidal.η (F) := by
    apply (cancel_epi (Functor.LaxMonoidal.ε (F))).mp
    rw [Functor.Monoidal.ε_η]
    have u : Functor.LaxMonoidal.ε (F) = (V).map (Functor.LaxMonoidal.ε ((J) ⋙ Center.forget (D))) := by
      apply ObjectProperty.hom_ext
      apply NatTrans.ext
      funext x
      change (𝟙 x ≫ 𝟙 _) ≫ (λₗ[C] x).inv = 𝟙 _ ≫ (λₗ[C] x).inv
      simp
    rw [u,← Functor.map_comp,Functor.Monoidal.ε_η,CategoryTheory.Functor.map_id]
    rfl
  rw [h]
  rfl

end CatLib.ActionEnd
