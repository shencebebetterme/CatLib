/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 23:44:18 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.Transpose
public import CatLib.TensorCategory.Module.TransportMark
public import CatLib.TensorCategory.Module.MarkedPullback

/-! # Transposing a monoidal restriction comparison -/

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

private theorem identity_of_eq {C N : Type*} [Category* C] [Category* N]
    [MonoidalCategory C] (s t : MonoidalLeftAction C N) (e : t = s) :
    ∃ z : @Functor.LeftLinear N N _ _ (𝟭 N) C _ _ s t,
      ∀ c n, HEq (iso s t z c n).hom (𝟙 ((@actionLeft C N _ _ _ s c).obj n)) := by
  subst t
  let := s
  exact ⟨(ModuleFunctor.id C N).linear,fun _ _ => HEq.rfl⟩

variable {k : Type v} [Field k] {A B E W : Type*}
    [Category.{v} A] [Category.{v} B] [Category.{v} E] [Category.{v} W]
    [MonoidalCategory A] [RigidCategory A] [FiniteTensorCategory k B] [FiniteTensorCategory k E]
    [Abelian W] [Linear k W] [s : MonoidalLeftAction A W] [∀ X : A, (actionLeft W X).Linear k]
    (F : B ⥤ DualModuleCategory A W k) [F.Monoidal]
    [l : letI := RestrictAction.action F W; LinearModuleCategory B W k]
    (b : letI := RestrictAction.action F W; DualModel k B W E)
    (j : A ⥤ E) [j.Monoidal]
set_option quotPrecheck false
local notation "T" => RestrictAction.action F W
local notation "R" => doubleDualAction k A W ⋙ dualTensorFunctor k F W
local notation "V" => (letI := (T); letI := b.evalAction; RestrictAction.action j W)
local notation "Q" => b.equiv.functor
variable (p : letI := RestrictAction.action F W; j ⋙ b.equiv.functor ≅
      doubleDualAction k A W ⋙ dualTensorFunctor k F W)
    [pm : letI := RestrictAction.action F W; letI := b.monoidal; p.hom.IsMonoidal]

include p pm in
/-- The second factor of a forward diagram acts through the specified
right action, with the prescribed comparison on every object. -/
theorem right_of_square :
    letI := (T)
    ∃ z : @Functor.LeftLinear W W _ _ (𝟭 W) A _ _ s (V),
      ∀ c n, (iso s (V) z c n).hom = (p.hom.app c).unmop.hom.hom.app n := by
  let := (T)
  let := b.monoidal
  obtain ⟨y,hy⟩ := identity_of_eq s (RestrictAction.action (R) W)
    (DualModel.restricted_action F)
  obtain ⟨z,hz⟩ := MarkedTriangle.mark (Q) j (R) p (𝟭 W) y
  refine ⟨z,?_⟩
  intro c n
  have h := congrArg Iso.hom (hz c n)
  change _ = (p.hom.app c).unmop.hom.hom.app n ≫
    (iso s (RestrictAction.action (R) W) y c n).hom at h
  exact h.trans ((congrArg ((p.hom.app c).unmop.hom.hom.app n ≫ ·)
    (eq_of_heq (hy c n))).trans (Category.comp_id _))


variable [FiniteAbelianCategory k W]
    (eb : letI := RestrictAction.action F W; IsExactModuleAction B W)
    (nz : ∃ n : W, ¬ IsZero n)
    (z : @Functor.LeftLinear W W _ _ (𝟭 W) A _ _ s
      (letI := RestrictAction.action F W; letI := b.evalAction; RestrictAction.action j W))
    (h : letI := RestrictAction.action F W
         ∀ c n, (iso s (letI := b.evalAction; RestrictAction.action j W) z c n).hom =
           (p.hom.app c).unmop.hom.hom.app n)
local notation "P" => (b.transpose eb nz).equiv.functor
local notation "L" => (P) ⋙ pull j z k
local notation "U" => iso s (V) z

include h in
omit pm in
theorem transpose_pull_map (X : B) (c : A) (n : W) :
    letI := (T)
    letI := b.evalAction
    letI := b.evalLinear eb
    μₗ (F.obj X).unmop.obj.toFunctor c n =
      μₗ (((L).obj X).unmop.obj.toFunctor) c n := by
  let := (T)
  let := b.evalAction
  let := b.evalLinear eb
  let G := (F.obj X).unmop.obj.toFunctor
  let H := ((Q).obj (j.obj c)).unmop.obj.toFunctor
  have e := (p.hom.app c).unmop.hom.comm X n
  change μₗ H X n ≫ (p.hom.app c).unmop.hom.hom.app (G.obj n) =
    G.map ((p.hom.app c).unmop.hom.hom.app n) ≫ δₗ G c n at e
  apply (cancel_epi (U c (G.obj n)).hom).mp
  erw [pull_map j z k ((P).obj X)]
  change _ = δₗ H X n ≫ G.map (U c n).hom
  apply (cancel_epi (μₗ H X n)).mp
  erw [← Category.assoc,h,e,Category.assoc,δₗ_comp_μₗ,Category.comp_id,
    ← Category.assoc,μₗ_comp_δₗ,Category.id_comp,h]

include h in
omit pm in
/-- Dual restriction recovers the quotient as a strong monoidal
functor. The comparison is the identity after evaluation. -/
theorem transpose_pull :
    letI := (T)
    letI := b.evalAction
    letI := b.evalLinear eb
    letI := (b.transpose eb nz).monoidal
    ∃ e : F ≅ (L), e.hom.IsMonoidal ∧
      ∀ X n, (e.hom.app X).unmop.hom.hom.app n = 𝟙 _ := by
  let := (T)
  let := b.evalAction
  let := b.evalLinear eb
  let := (b.transpose eb nz).monoidal
  let u (X : B) : (F.obj X).unmop.obj ≅ ((L).obj X).unmop.obj := by
    refine ModuleFunctor.isoMk (Iso.refl (F.obj X).unmop.obj.toFunctor) ?_ ?_ <;>
      intro c n <;> change _ ≫ 𝟙 _ = c ⊴ₗ 𝟙 _ ≫ _ <;>
      rw [Category.comp_id,actionHomRight_id,Category.id_comp]
    · exact transpose_pull_map F b j p eb nz z h X c n
    · exact (transpose_pull_map F b j p eb nz z h X c n).symm
  let e : F ≅ (L) := NatIso.ofComponents (fun X => (ObjectProperty.isoMk _ (u X)).mop) (by
    intro X Y f
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    change (F.map f).unmop.hom.hom ≫ 𝟙 _ = 𝟙 _ ≫ (F.map f).unmop.hom.hom
    simp)
  refine ⟨e,?_,fun _ _ => rfl⟩
  constructor
  · apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext n
    change (ε F).unmop.hom.hom.app n ≫ 𝟙 _ =
      (𝟙 _ ≫ 𝟙 _) ≫ (𝟙 _ ≫ (𝟙 _ ≫ (ε F).unmop.hom.hom.app n))
    simp
  · intro X Y
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext n
    change (μ F X Y).unmop.hom.hom.app n ≫ 𝟙 _ =
      ((F.obj X).unmop.obj.toFunctor.map (𝟙 _) ≫ 𝟙 _) ≫
        (𝟙 _ ≫ 𝟙 _) ≫ (𝟙 _ ≫ (𝟙 _ ≫ (μ F X Y).unmop.hom.hom.app n))
    simp

end CatLib.IdentityLineator
