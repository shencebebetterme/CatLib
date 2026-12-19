/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 23:55:08 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.TransposeRestriction

/-! # A quotient comparison on the common module -/

@[expose] public section
noncomputable section
namespace CatLib.IdentityLineator
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory DualModuleCategory MonoidalOpposite ShortComplex
open RightExactModuleFunctor
set_option maxRecDepth 4600
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
universe l u v w
attribute [local instance] Abelian.hasFiniteBiproducts regularLinearModuleCategory
attribute [local instance] endofunctorMonoidalCategory
open scoped CategoryTheory.Prod
open scoped MonoidalRightAction
open Functor.LeftLinear Functor.LaxLeftLinear
open RestrictAction
open RelativeSequence Functor.OplaxLeftLinear Functor.LaxMonoidal
set_option backward.isDefEq.respectTransparency false
variable {k : Type v} [Field k] {C B E N : Type*}
    [Category.{v} C] [Category.{v} B] [Category.{v} E] [Category.{v} N]
    [MonoidalCategory C] [RigidCategory C] [FiniteTensorCategory k B] [FiniteTensorCategory k E]
    [Abelian N] [Linear k N]
    [a : MonoidalLeftAction C N] [∀ c : C, (actionLeft N c).Linear k]
    [MonoidalLeftAction B N] [LinearModuleCategory B N k]
    (b : DualModel k B N E)
    (K : C ⥤ B) [K.Monoidal]
    (x : @Functor.LeftLinear N N _ _ (𝟭 N) C _ _ a (RestrictAction.action K N))
    (F : E ⥤ DualModuleCategory C N k) [F.Monoidal]
    (f : F ≅ b.equiv.functor ⋙ pull K x k)
    [fm : letI := b.monoidal; f.hom.IsMonoidal]
set_option quotPrecheck false
local notation "H" => b.equiv.functor
local notation "P" => pull K x k
local notation "S" => RestrictAction.action F N
local notation "T" => b.evalAction
local notation "U" => iso a (RestrictAction.action K N) x

open Functor.OplaxMonoidal
omit [∀ c : C, (actionLeft N c).Linear k] in
include f fm in
/-- Retain the prescribed quotient comparison after forgetting the
exterior module structure. -/
theorem quotient_lineator :
    ∃ z : @Functor.LeftLinear N N _ _ (𝟭 N) E _ _ (S) (T),
      ∀ d n, (iso (S) (T) z d n).hom = (f.inv.app d).unmop.hom.hom.app n := by
  let := b.monoidal
  let : f.symm.hom.IsMonoidal := inferInstanceAs f.inv.IsMonoidal
  let t := triangle F (P) (H) f.symm N
  let r := @Functor.LeftLinear.toLaxLeftLinear N N _ _ (𝟭 N) E _ _ (S) t.other t.linear
  let u : @Functor.LaxLeftLinear N N _ _ (𝟭 N) E _ _ (S) (T) :=
    @Functor.LaxLeftLinear.mk N N _ _ (𝟭 N) E _ _ (S) (T)
      (fun X n => (f.inv.app X).unmop.hom.hom.app n)
      (fun g n => r.μₗ_naturality_left g n)
      (fun X {_ _} g => r.μₗ_naturality_right X g)
      (by
        intro X Y n
        have e : (letI := t.other; (αₗ X Y n).hom) = (letI := b.evalAction; (αₗ X Y n).hom) := by
          let w := (δ (H) X Y).unmop.hom.hom.app n
          change w ≫ (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ = w ≫ 𝟙 _
          simp
        have h := r.μₗ_associativity X Y n
        erw [e] at h
        exact h)
      (by
        intro n
        have e : (letI := t.other; (λₗ[E] n).hom) = (letI := b.evalAction; (λₗ[E] n).hom) := by
          let w := (η (H)).unmop.hom.hom.app n
          change w ≫ (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ = w ≫ 𝟙 _
          simp
        have h := r.μₗ_unitality n
        erw [e] at h
        exact h)
  exact ⟨@ModuleInternalHom.leftLinearOfIsIso E N _ _ _ (S) N _ (T) (𝟭 N) u
    (fun X n => (iso (S) t.other t.linear X n).isIso_hom),fun _ _ => rfl⟩

end CatLib.IdentityLineator
