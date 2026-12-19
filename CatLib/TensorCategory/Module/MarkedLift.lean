/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 22:55:29 +08:00
-/
module

public import CatLib.TensorCategory.Module.MarkedPullback
public import CatLib.TensorCategory.Module.ExtensionUniqueness

/-! # Comparing lifts with the prescribed components on the module -/

@[expose] public section
noncomputable section
namespace CatLib.ExtensionLift
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open Functor.OplaxLeftLinear Functor.LaxLeftLinear Functor.LeftLinear
set_option maxRecDepth 4600
set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 4096
universe l u v w
open MonoidalOpposite
open scoped CategoryTheory.Prod MonoidalRightAction
attribute [local instance] Abelian.hasFiniteBiproducts endofunctorMonoidalCategory
set_option backward.isDefEq.respectTransparency false
open IdentityLineator RestrictAction RightExactModuleFunctor
variable {k : Type l} [Field k] {A B D M N : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} D]
    [Category.{v} M] [Category.{v} N]
    [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory D]
    [RightRigidCategory B]
    [Abelian M] [Linear k M] [Abelian N] [Linear k N]
    [MonoidalLeftAction A M] [s : MonoidalLeftAction B N] [MonoidalLeftAction D N]
    (H : B ⥤ D) [H.Monoidal]
    (z : @Functor.LeftLinear N N _ _ (𝟭 N) B _ _ s (action H N))
    (i : A ⥤ B) (j : A ⥤ D) [i.Monoidal] [j.Monoidal]
    (p : i ⋙ H ≅ j)
    (J : M ⥤ N)
    (x : letI := action i N; J.LeftLinear A)
    (y : letI := action j N; J.LeftLinear A)
set_option quotPrecheck false
local notation "T" => pull H z k
local notation "a₀" => (letI := action i N; letI := x; μₗ (C := A) J)
local notation "b₀" => (letI := action j N; letI := y; μₗ (C := A) J)


variable (r : rightExactLinear k M N J)

def markedOf :
    letI := action i N
    RightExactModuleFunctor A M N k := by
  letI := action i N
  exact ⟨{ toFunctor := J, linear := x }, r⟩

local notation "I" => markedOf i J x r
local notation "K" => markedOf j J y r

/-- The lifts of module endofunctors agree monoidally across a
comparison of marked extensions. -/
theorem marked_square
    (h : ∀ a m, (iso s (action H N) z (i.obj a) (J.obj m)).hom ≫ a₀ a m =
      p.hom.app a ⊵ₗ J.obj m ≫ b₀ a m)
    (r₁ : (orbit i (I)).IsEquivalence)
    (s' : (orbit j (K)).IsEquivalence) :
    letI := r₁
    letI := s'
    ∃ e : lift j (K) ⋙ (T) ≅ lift i (I), e.hom.IsMonoidal ∧
      ∀ X m, (e.hom.app X).unmop.hom.hom.app (J.obj m) ≫
        (atSlice i (I) X m).hom = (atSlice j (K) X m).hom := by
  let U := lift j (K)
  let V := U ⋙ (T)
  let t (X : DualModuleCategory A M k) :
      J ⋙ (V.obj X).unmop.obj.toFunctor ≅ X.unmop.obj.toFunctor ⋙ J :=
    NatIso.ofComponents (atSlice j (K) X) (by intro m n g; exact natural_obj j (K) X g)
  refine unique i (I) V t ?_ ?_ ?_ ?_
  · intro X
    let := action j N
    intro a m
    let P := (U.obj X).unmop.obj.toFunctor
    let u := iso s (action H N) z (i.obj a)
    have e := ((comparison j (K)).hom.app X).hom.comm a m
    change (μₗ (U.obj X).unmop.obj.toFunctor (j.obj a) (J.obj m) ≫ P.map (b₀ a m)) ≫
      (t X).hom.app (a ⊙ₗ m) = j.obj a ⊴ₗ (t X).hom.app m ≫
        b₀ a (X.unmop.obj.toFunctor.obj m) ≫ J.map (μₗ X.unmop.obj.toFunctor a m) at e
    apply (cancel_epi (u (P.obj (J.obj m))).hom).mp
    change _ ≫ (μₗ (V.obj X).unmop.obj.toFunctor (i.obj a) (J.obj m) ≫ P.map (a₀ a m)) ≫
      (t X).hom.app (a ⊙ₗ m) = _ ≫ i.obj a ⊴ₗ (t X).hom.app m ≫
        a₀ a (X.unmop.obj.toFunctor.obj m) ≫ J.map (μₗ X.unmop.obj.toFunctor a m)
    erw [Category.assoc,pull_map_assoc H z k (U.obj X),← P.map_comp_assoc,h,P.map_comp,
      Category.assoc,← μₗ_naturality_left_assoc,← Category.assoc _ _ ((t X).hom.app _),
      e,← action_exchange_assoc,iso_naturality_assoc H z]
    erw [← Category.assoc (u _).hom,h,Category.assoc]
    rfl
  · intro X Y f m
    exact natural j (K) f m
  · intro m
    change ((𝟙 _ ≫ 𝟙 _) ≫ (unit j (K)).hom.unmop.hom.hom.app (J.obj m)) ≫
      (atSlice j (K) _ m).hom = 𝟙 _
    rw [Category.id_comp,Category.id_comp]
    exact unit_app j (K) m
  · intro X Y m
    change ((𝟙 _ ≫ 𝟙 _) ≫ (mul j (K) X Y).hom.unmop.hom.hom.app (J.obj m)) ≫
      (atSlice j (K) _ m).hom = _
    rw [Category.id_comp,Category.id_comp]
    exact mul_app j (K) X Y m


end CatLib.ExtensionLift
