/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 13:07:15 +08:00
-/
module

public import CatLib.FusionCategory.Center.MixedTranslation
public import CatLib.FusionCategory.Center.ModuleOverlap
public import CatLib.FusionCategory.SemisimpleDual
public import CatLib.FusionCategory.MoritaWitness

/-! # Mixed overlap of vacuum columns

The rank of the category of module functors from M to N is the dot
product of the two central vacuum columns. We apply the regular overlap
formula over the reverse dual at M and compare the second column using
the lineators of the module functors.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.ModuleProjection
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
open DualModuleCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
attribute [local instance] centerRigid fusionCategory_center

section Reindex
variable {C D X : Type*} [Category* C] [FusionCategory k C]
    [Category* D] [FusionCategory k D]
    [Category* X] [Abelian X] [Linear k X] [MonoidalLeftAction D X]
    [LinearModuleCategory D X k]
local instance mixedOverlapX (A : D) : PreservesFiniteColimits (actionLeft X A) := (actionLeft_exact A).2

private theorem regular_reindex [Fintype (SimpleClass (Center C))] [Finite (SimpleClass X)]
    (s : ∀ x : X, IsFiniteSemisimple x) (J : Center C ⥤ Center D) [J.IsEquivalence] :
    ∑ b : SimpleClass (Center C), Module.finrank k (𝟙_ D ⟶ (J.obj b.rep).1) *
      Module.finrank k (𝟙_ (DualModuleCategory D X k) ⟶ centralActionObj (M := X) k (J.obj b.rep)) =
      Nat.card (SimpleClass X) := by
  let e := SimpleClass.equivOfEquivalence J.asEquivalence
  let := Fintype.ofEquiv _ e
  refine Eq.trans ?_ (regular_overlap k (C := D) s)
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro b _
  let i := (SimpleClass.mapRepIso J b).symm
  let F := centerAction D X k ⋙ Center.forget (DualModuleCategory D X k)
  exact congrArg₂ (· * ·)
    (Linear.homCongr k (Iso.refl (𝟙_ D)) ((Center.forget D).mapIso i)).finrank_eq
    (Linear.homCongr k (Iso.refl (𝟙_ (DualModuleCategory D X k))) (F.mapIso i)).finrank_eq

end Reindex

universe u v w z
variable {C : Type u} [Category.{v} C] [FusionCategory k C]
    {M : Type w} [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [FiniteAbelianCategory k M]
    {N : Type z} [Category.{v} N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
    [LinearModuleCategory C N k] [FiniteAbelianCategory k N]

local notation "R" => (DualModuleCategory C M k)ᴹᵒᵖ
local notation "K" => RightExactModuleFunctor C M N k
local instance mixedOverlapM (X : C) : PreservesFiniteColimits (actionLeft M X) := (actionLeft_exact X).2
local instance mixedOverlapN (X : C) : PreservesFiniteColimits (actionLeft N X) := (actionLeft_exact X).2

/-- The mixed overlap formula for finite semisimple module categories.
Only M has to be nonzero and indecomposable. -/
theorem mixed_overlap [Nonempty (SimpleClass M)] [Fintype (SimpleClass (Center C))]
    (sm : ∀ m : M, IsFiniteSemisimple m) (sn : ∀ n : N, IsFiniteSemisimple n)
    (im : IsIndecomposableSemisimpleAction (C := C) (M := M)) :
    ∑ b : SimpleClass (Center C),
      Module.finrank k (𝟙_ (DualModuleCategory C M k) ⟶ centralActionObj (M := M) k b.rep) *
      Module.finrank k (𝟙_ (DualModuleCategory C N k) ⟶ centralActionObj (M := N) k b.rep) =
      Nat.card (SimpleClass K) := by
  let m := Classical.arbitrary (SimpleClass M)
  have faithful := faithful_of_nonzero k (C := C) (M := M) ⟨m.rep, Simple.not_isZero m.rep⟩
  have em : IsExactModuleAction C M := fun _ _ _ => projective_of_semisimple sm _
  have en : IsExactModuleAction C N := fun _ _ _ => projective_of_semisimple sn _
  let := fusion k sm im
  let d := FusionCategory.reverseTensor (k := k) (C := DualModuleCategory C M k)
  let := d.rigid
  let := RightExactModuleFunctor.abelian k C M N
  let := RightExactModuleFunctor.finiteAbelian k C M N
  let := FiniteAbelianCategory.finite_simples (C := K) (k := k)
  let := precompositionLinearModuleCategory k em en
  let : Projective (𝟙_ R) := FusionCategory.projective k _
  have sk := (precompositionExact k em en).semisimple k
  let (m : M) : (actionRight C m).Additive := Functor.additive_of_preserves_binary_products _
  let := centerActionIsEquivalenceOfFaithful k faithful
  let J := centerAction C M k ⋙ CenterOpposite.functor (DualModuleCategory C M k)
  refine Eq.trans ?_ (regular_reindex k (C := C) (D := R) sk J)
  apply Finset.sum_congr rfl
  intro b _
  let a : (𝟙_ (DualModuleCategory C M k) ⟶ centralActionObj (M := M) k b.rep) ≃ₗ[k]
      (𝟙_ R ⟶ (J.obj b.rep).1) :=
    { toFun f := f.mop
      invFun f := f.unmop
      left_inv _ := rfl
      right_inv _ := rfl
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  let (A : R) : PreservesFiniteColimits (actionLeft K A) := (actionLeft_exact A).2
  exact congrArg₂ (· * ·) a.finrank_eq (moritaVacuumEquiv k em en faithful b.rep).finrank_eq

end CatLib.FusionCenter.ModuleProjection
