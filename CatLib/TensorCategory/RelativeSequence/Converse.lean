/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 12:00:38 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.Induction
public import CatLib.TensorCategory.Module.RelativeContraction

/-! # Recognition by the universal property of the induction pairing -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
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

omit [IsAlgClosed k] [FiniteAbelianCategory k M] in
theorem homPair_exact {m : M} {H : M → A} (t : ∀ n, ModuleInternalHom A m n (H n))
    (ex : IsExactModuleAction A M) :
    letI := RestrictAction.right i B
    rightExactBalanced A B M B k (homPair (M := B) t) := by
  let := RestrictAction.right i B
  let := TensorFunctor.colimits k (F := i)
  have reg : rightExactBalanced A B A B k (regularTensor A B) := by
    apply RelativeDeligneTensorProduct.rightExact_regularTensor
    · intro X
      exact ⟨inferInstanceAs (PreservesFiniteColimits (tensorRight (i.obj X))),
        inferInstanceAs ((tensorRight (i.obj X)).Linear k)⟩
    · intro Y
      exact ⟨inferInstanceAs (PreservesFiniteColimits (i ⋙ tensorLeft Y)),
        inferInstanceAs ((i ⋙ tensorLeft Y).Linear k)⟩
  exact pullLeft_rightExact (moduleFunctor t) k
    ⟨preservesFiniteColimits_of_exactAction t ex,target_linear t k⟩ ⟨_,reg⟩

/-- Only two target categories are needed to test the universal property. -/
def Universal : Prop :=
  letI := RestrictAction.right i B
  (relativeDeligneRestriction B k (pairing i T lin)).IsEquivalence ∧
  (relativeDeligneRestriction N k (pairing i T lin)).IsEquivalence

variable [i.Full]

omit [FiniteAbelianCategory k M] [FiniteAbelianCategory k N] in
/-- If the balanced action exhibits a relative product, each internal
Hom in the slice embeds in the image of the corresponding internal Hom
over A. -/
theorem closed_of_universal (ex : IsExactModuleAction A M) (uv : Universal i T lin) :
    Closed i T := by
  let := RestrictAction.right i B
  intro m _ n U u
  choose H rep using fun y : M => exists_rep (C := A) k m y
  let t := fun y => (rep y).some
  let S := pairing i T lin
  let L := S.obj.atObject m
  have surj := contraction_of_universal t S (homPair_exact i t ex)
    uv.1.essSurj uv.2.full U (𝟙_ B) n
  let a := λₗ[B] ((slice T).obj n)
  obtain ⟨g,hg⟩ := surj (actingHomEquiv u U (𝟙 _) ≫ a.inv)
  let b : B := (𝟙_ B) ⊗ i.obj (H n)
  let v := (S.obj.evaluationMap t (𝟙_ B) n) ≫ a.hom
  have fac : L.map g ≫ v = actingHomEquiv u U (𝟙 _) := by
    unfold v
    rw [← Category.assoc]
    change S.obj.contract _ g (t n).eval ≫ a.hom = _
    exact (congrArg (· ≫ a.hom) hg).trans (by rw [Category.assoc,a.inv_hom_id,Category.comp_id])
  let r := (actingHomEquiv u b).symm v
  have split : g ≫ r = 𝟙 U := by
    apply (actingHomEquiv u U).injective
    refine (u.homEquiv_comp g r).trans ?_
    change (g ⊵ₗ (slice T).obj m) ≫ actingHomEquiv u b r = _
    rw [show actingHomEquiv u b r = v from Equiv.apply_symm_apply _ _]
    rw [← fac]
    change (g ⊵ₗ (slice T).obj m) ≫ v = (g ⊙ₗₘ (slice T).map (𝟙 m)) ≫ v
    rw [(slice T).map_id,actionHom_id]
  let := mono_of_mono_fac split
  exact (TensorFunctor.image_subcategory k i).subquotient
    ⟨_,g,𝟙 _,inferInstance,inferInstance⟩ ⟨_,⟨(λ_ _).symm⟩⟩

/-- Etingof–Gelaki, Theorem 3.6(i)–(ii), assuming dominance.
The two universal tests imply the unrestricted universal property via
`induction`. -/
theorem universal_iff (e : Extends i T) (dom : Surjective B T)
    (ex : IsExactModuleAction A M) (ind : IsIndecomposableModuleCategory k A M)
    (nz : ∃ m : M, ¬ IsZero m) :
    Universal i T lin ↔ (Normal B T ∧ ∀ X, i.essImage X ↔ kernel B T X) := by
  rw [e.normal_iff nz]
  refine ⟨closed_of_universal i T lin ex,fun h => ?_⟩
  let := RestrictAction.right i B
  have tr := e.transitive dom (ind.transitive k ex)
  exact ⟨(induction i T lin h tr nz).universal B,(induction i T lin h tr nz).universal N⟩

end RelativeSequence
end CatLib
