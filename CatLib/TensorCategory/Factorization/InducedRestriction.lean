/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 22:39:19 +08:00
-/
module

public import CatLib.TensorCategory.Module.InducedRestriction
public import CatLib.TensorCategory.Factorization.RegularQuotient
public import CatLib.TensorCategory.Module.FreeRelativeProduct

/-! # The induced module of an exact factorization -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteFactorization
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
set_option backward.isDefEq.respectTransparency false
open RelativeSequence
variable {k : Type v} [Field k] [IsAlgClosed k] {A C M Q : Type*} {B W : Type (v+1)}
    [Category.{v} A] [Category.{v} B] [Category.{v} C] [Category.{v} M]
    [Category.{v} Q] [Category.{v} W]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    [FiniteTensorCategory k Q]
    [Abelian M] [Linear k M] [Abelian W] [Linear k W]
    [MonoidalLeftAction A M] [MonoidalLeftAction B W] [LinearModuleCategory B W k]
    {i : A ⥤ B} [i.Additive] [i.Monoidal] [IsTensorFunctor k i] [i.Full]
    {j : C ⥤ B} [j.Additive] [j.Monoidal] [IsTensorFunctor k j] [j.Full]
    (h : Exact (k := k) j i)
    (c : DualModel k C C Q)
    (S : DeligneTensorProduct.{v,v+1} k Q M W)
    (I : letI := RestrictAction.action i W; RightExactModuleFunctor A M W k)

set_option quotPrecheck false
local notation "J" => ExtensionLift.underlying i I
local notation "R" => InducedModule.paired i I
local notation "U" => c.base.functor ⋙ j
local notation "K" => firstFactor c ⋙ j

include h in
/-- Multiplication makes B free as a right A-module. -/
theorem Exact.free_right :
    letI := RestrictAction.right i B
    FreeBalanced.Free.{v,v+1} k A (U) := by
  let := RestrictAction.right i B
  let := c.base_linear
  let e : A ≌ A := CategoryTheory.Equivalence.refl
  let : e.functor.Linear k := inferInstanceAs ((𝟭 A).Linear k)
  refine ⟨h.product.ofEquivalences e c.base,⟨NatIso.ofComponents (fun _ => Iso.refl _) ?_⟩⟩
  rintro ⟨a,x⟩ ⟨b,y⟩ ⟨f,g⟩
  change (j.map (c.base.functor.map g) ⊗ₘ i.map f) ≫ 𝟙 _ =
    𝟙 _ ≫ (j.map (c.base.functor.map g) ⊙ᵣₘ f)
  rw [Category.comp_id,Category.id_comp,MonoidalRightAction.actionHom_def,
    MonoidalCategory.tensorHom_def]
  rfl

omit [IsAlgClosed k] [i.Additive] [IsTensorFunctor k i] [i.Full] in
theorem right_rex (X : A) :
    letI := RestrictAction.right i B
    rightExactLinear k B B (MonoidalRightAction.actionRight B X) := by
  let := RestrictAction.right i B
  exact ⟨inferInstanceAs (PreservesFiniteColimits (tensorRight (i.obj X))),
    inferInstanceAs ((tensorRight (i.obj X)).Linear k)⟩

include h in
/-- If restriction to the first factor is the free action on M,
the same module with the full B-action realizes B ⊠_A M. -/
theorem Exact.induced_universal
    (p : letI := RestrictAction.action (K) W
         FreeModulePresentation.pair Qᴹᵒᵖ (J) ≅ ((unmopFunctor Q).prod (𝟭 M)) ⋙ S.tensor.obj) :
    letI := RestrictAction.right i B
    ∀ (P : Type (v+1)) [Category.{v} P] [Abelian P] [Linear k P],
      (relativeDeligneRestriction P k (R)).IsEquivalence := by
  let := RestrictAction.right i B
  let := RestrictAction.action (K) W
  apply FreeBalanced.universal (h.free_right c) (right_rex (k := k) (i := i)) (R) S.swap
  refine NatIso.ofComponents (fun v => p.symm.app (mop v.2,v.1)) ?_
  rintro ⟨m,X⟩ ⟨n,Y⟩ ⟨f,g⟩
  have w := p.inv.naturality (g.mop ×ₘ f)
  change S.tensor.obj.map (g ×ₘ f) ≫ _ = _ ≫ (g.mop ⊙ₗₘ (J).map f) at w
  change S.tensor.obj.map (g ×ₘ f) ≫ _ = _ ≫ ((U).map g ⊙ₗₘ (J).map f)
  rw [actionHom_def] at w ⊢
  exact w

include h in
theorem Exact.induced_orbit
    (p : letI := RestrictAction.action (K) W
         FreeModulePresentation.pair Qᴹᵒᵖ (J) ≅ ((unmopFunctor Q).prod (𝟭 M)) ⋙ S.tensor.obj) :
    (ExtensionLift.orbit i I).IsEquivalence := by
  let := RestrictAction.action i W
  let := InducedModule.equivalence (P := W) i I (h.induced_universal c S I p)
  let : (unmopFunctor (RightExactModuleFunctor B W W k)).IsEquivalence :=
    (unmopEquiv _).isEquivalence_functor
  exact (inferInstance : (unmopFunctor _ ⋙ InducedModule.restriction i I (P := W)).IsEquivalence)

end CatLib.FiniteFactorization
