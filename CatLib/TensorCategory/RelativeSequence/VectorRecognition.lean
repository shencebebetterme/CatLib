/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:33:42 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.Recognition
public import CatLib.TensorCategory.Module.VectorContraction

/-! # Recovering the kernel by finite-dimensional tests -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option maxHeartbeats 800000
namespace RelativeSequence
open ModuleWeight ModuleInternalHom

universe l v
variable {k : Type l} [Field k] [IsAlgClosed k] {A B C M N : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} C] [Category.{v} M] [Category.{v} N]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
    [Abelian N] [Linear k N] [FiniteAbelianCategory k N]
    [MonoidalLeftAction A M] [LinearModuleCategory A M k]
    [MonoidalLeftAction B N] [LinearModuleCategory B N k]
    (i : A ⥤ B) [i.Additive] [i.Monoidal] [IsTensorFunctor k i]
    (T : DeligneTensorProduct.{v,max (v+1) l} k C M N)
open scoped MonoidalRightAction CategoryTheory.Prod
open Functor.LaxLeftLinear Functor.LeftLinear
variable (lin : letI := RestrictAction.action i N; (slice T).LeftLinear A)
open BalancedBifunctor

set_option backward.isDefEq.respectTransparency false
/-- Test induction only on finite-dimensional vector spaces. -/
def VectorTest : Prop :=
  letI := RestrictAction.right i B
  (vectorRestriction (pairing i T lin)).IsEquivalence

omit [FiniteAbelianCategory k M] in
/-- An internal Hom in the slice is a quotient of an object in the
image. It suffices to lift a projective cover of the internal Hom. -/
theorem closed_of_vector [i.Full] (ex : IsExactModuleAction A M) (test : VectorTest i T lin) :
    Closed i T := by
  let := RestrictAction.right i B
  let : (vectorRestriction (pairing i T lin)).IsEquivalence := test
  intro m _ n U u
  choose H rep using fun y : M => exists_rep (C := A) k m y
  let t := fun y => (rep y).some
  let S := pairing i T lin
  let L := S.obj.atObject m
  let x := Projective.over U
  let p : x ⟶ U := Projective.π U
  have surj := contraction_of_vector S t (homPair_exact i t ex) x (𝟙_ B) n
  let a := λₗ[B] ((slice T).obj n)
  obtain ⟨g,hg⟩ := surj (actingHomEquiv u x p ≫ a.inv)
  let b : B := (𝟙_ B) ⊗ i.obj (H n)
  let v := (S.obj.evaluationMap t (𝟙_ B) n) ≫ a.hom
  have fac : L.map g ≫ v = actingHomEquiv u x p := by
    unfold v
    rw [← Category.assoc]
    change S.obj.contract _ g (t n).eval ≫ a.hom = _
    exact (congrArg (· ≫ a.hom) hg).trans (by rw [Category.assoc,a.inv_hom_id,Category.comp_id])
  let r := (actingHomEquiv u b).symm v
  have split : g ≫ r = p := by
    apply (actingHomEquiv u x).injective
    refine (u.homEquiv_comp g r).trans ?_
    change (g ⊵ₗ (slice T).obj m) ≫ actingHomEquiv u b r = _
    rw [show actingHomEquiv u b r = v from Equiv.apply_symm_apply _ _]
    rw [← fac]
    change (g ⊵ₗ (slice T).obj m) ≫ v = (g ⊙ₗₘ (slice T).map (𝟙 m)) ≫ v
    rw [(slice T).map_id,actionHom_id]
  let := epi_of_epi_fac split
  exact (TensorFunctor.image_subcategory k i).subquotient
    ⟨_,𝟙 b,r,inferInstance,inferInstance⟩ ⟨_,⟨(λ_ _).symm⟩⟩

end RelativeSequence
end CatLib
