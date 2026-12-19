/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 23:58:29 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.TransposeAlong
public import CatLib.TensorCategory.RelativeSequence.QuotientLineator

/-! # Recovering translations from a quotient comparison -/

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

variable [l : letI := RestrictAction.action F N; LinearModuleCategory E N k]
    (z : @Functor.LeftLinear N N _ _ (𝟭 N) E _ _ (RestrictAction.action F N) b.evalAction)
    (h : ∀ d n, (iso (RestrictAction.action F N) b.evalAction z d n).hom =
       (f.inv.app d).unmop.hom.hom.app n)
    (nz : ∃ n : N, ¬ IsZero n)

local notation "Z" => iso (S) (T) z
local notation "L" => (b.transposeAlong z nz).equiv.functor
local notation "R" => doubleDualAction k C N ⋙ dualTensorFunctor k F N

include h in
omit fm [∀ c : C, (actionLeft N c).Linear k] in
/-- Equivariance of the original right comparison for the reconstructed
middle action. -/
theorem recover_translation_map (c : C) (d : E) (n : N) :
    letI := (S)
    μₗ ((L).obj (K.obj c)).unmop.obj.toFunctor d n ≫
        (U c ((F.obj d).unmop.obj.toFunctor.obj n)).hom =
      (F.obj d).unmop.obj.toFunctor.map (U c n).hom ≫
        δₗ (F.obj d).unmop.obj.toFunctor c n := by
  let := (S)
  let := b.monoidal
  let G := (F.obj d).unmop.obj.toFunctor
  let D := ((H).obj d).unmop.obj.toFunctor
  have w := (f.inv.app d).unmop.hom.comm c n
  change μₗ (((P).obj ((H).obj d)).unmop.obj.toFunctor) c n ≫
    (f.inv.app d).unmop.hom.hom.app (c ⊙ₗ n) =
    c ⊴ₗ (f.inv.app d).unmop.hom.hom.app n ≫ μₗ G c n at w
  have l := (f.inv.app d).unmop.hom.hom.naturality (U c n).hom
  change D.map (U c n).hom ≫ (f.inv.app d).unmop.hom.hom.app (c ⊙ₗ n) =
    (f.inv.app d).unmop.hom.hom.app (K.obj c ⊙ₗ n) ≫ (F.obj d).unmop.obj.toFunctor.map (U c n).hom at l
  apply (cancel_epi (Z d (K.obj c ⊙ₗ n)).hom).mp
  rw [← Category.assoc,DualModel.transposeAlong_map,Category.assoc,h,
    ← iso_naturality K x c ((f.inv.app d).unmop.hom.hom.app n),h,← Category.assoc
      ((f.inv.app d).unmop.hom.hom.app _),← l]
  apply (cancel_epi (μₗ D (K.obj c) n)).mp
  erw [μₗ_comp_δₗ_assoc,← Category.assoc,← Category.assoc,← pull_map K x k,
    Category.assoc,Category.assoc,← Category.assoc (μₗ _ c n),w,Category.assoc,
    μₗ_comp_δₗ,Category.comp_id]
  rfl

include h in
omit fm in
/-- Under the double centralizer equivalence the second embedding is
the monoidal functor of exterior translations. -/
theorem recover_translations :
    letI := (S)
    letI := (b.transposeAlong z nz).monoidal
    ∃ p : K ⋙ (L) ≅ (R), p.hom.IsMonoidal := by
  let := (S)
  let := (b.transposeAlong z nz).monoidal
  let u (c : C) : ((L).obj (K.obj c)).unmop.obj.toFunctor ≅
      ((R).obj c).unmop.obj.toFunctor :=
    NatIso.ofComponents (U c) (fun g => (iso_naturality K x c g).symm)
  let i (c : C) : ((L).obj (K.obj c)).unmop.obj ≅ ((R).obj c).unmop.obj := by
    have e : IsModuleNatTrans E (F := ((L).obj (K.obj c)).unmop.obj.toFunctor)
        (G := ((R).obj c).unmop.obj.toFunctor) (u c).hom :=
      fun d n => recover_translation_map b K x F f z h nz c d n
    exact ModuleFunctor.isoMk (u c) e (IsModuleNatTrans.inv (C := E)
      (F := ((L).obj (K.obj c)).unmop.obj.toFunctor)
      (G := ((R).obj c).unmop.obj.toFunctor) (u c) e)
  let p : K ⋙ (L) ≅ (R) := NatIso.ofComponents (fun c => (ObjectProperty.isoMk _ (i c)).mop) (by
    intro c d g
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext n
    exact @μₗ_naturality_left N N _ _ (𝟭 N) C _ _ a (RestrictAction.action K N)
      (@Functor.LeftLinear.toLaxLeftLinear N N _ _ _ C _ _ a (RestrictAction.action K N) x)
      c d g n)
  refine ⟨p,?_⟩
  constructor
  · apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext n
    change (((𝟙 _ ≫ 𝟙 _) ≫ (λₗ[B] n).inv) ≫ ε K ⊵ₗ n) ≫ (U (𝟙_ C) n).hom =
      𝟙 _ ≫ (λₗ[C] n).inv
    rw [Category.id_comp,Category.id_comp,Category.id_comp]
    exact @μₗ_unitality_inv N N _ _ (𝟭 N) C _ _ a (RestrictAction.action K N)
      (@Functor.LeftLinear.toLaxLeftLinear N N _ _ _ C _ _ a (RestrictAction.action K N) x) n
  · intro c d
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext n
    change (((𝟙 _ ≫ 𝟙 _) ≫ (αₗ (K.obj c) (K.obj d) n).inv) ≫ μ K c d ⊵ₗ n) ≫
      (U (c ⊗ d) n).hom = (K.obj c ⊴ₗ (U d n).hom ≫ (U c (d ⊙ₗ n)).hom) ≫
        𝟙 _ ≫ (αₗ c d n).inv
    rw [Category.id_comp,Category.id_comp,Category.id_comp,Category.assoc (K.obj c ⊴ₗ _)]
    exact (@μₗ_associativity_inv N N _ _ (𝟭 N) C _ _ a (RestrictAction.action K N)
      (@Functor.LeftLinear.toLaxLeftLinear N N _ _ _ C _ _ a (RestrictAction.action K N) x) c d n).symm

end CatLib.IdentityLineator
