/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 09:49:20 +08:00
-/
module

public import CatLib.TensorCategory.Module.RelativeFirstBalance
public import CatLib.TensorCategory.Factorization.ReverseTensor
public import CatLib.TensorCategory.Factorization.RegularIdentity

/-! # The first factor after tensor reversal acts by precomposition -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteFactorization
open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open scoped Classical
set_option maxRecDepth 4600
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
universe v
attribute [local instance] Abelian.hasFiniteBiproducts FiniteTensorCategory.reverseTensor

variable {k : Type v} [Field k] {C A : Type*} [Category.{v} A] [Category.{v} C]
    [FiniteTensorCategory k A] [FiniteTensorCategory k C]

open MonoidalLeftAction DualModuleCategory Functor.LaxMonoidal RelativeDeligneTensorProduct
variable {B : Type*} [Category.{v} B] [MonoidalCategory B]
    {M : Type*} [Category.{v} M] [Abelian M] [Linear k M]
    [MonoidalRightAction C M]

attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
variable [∀ X : Cᴹᵒᵖ, (actionLeft M X).Linear k]
    (F : B ⥤ DualModuleCategory Cᴹᵒᵖ M k) [F.Monoidal]
    (Z : Diagram k Cᴹᵒᵖ A)
set_option quotPrecheck false
local notation "P" => doubleDualAction k Cᴹᵒᵖ M ⋙ dualTensorFunctor k F M

/-- A monoidal comparison for the second factor induces precisely the
comparison with the restricted translations used for balancing. -/
theorem Diagram.exchangeTranslations :
    letI := RestrictAction.action F M
    ∀ (b : Z.middle ⥤ DualModuleCategory B M k) [b.Monoidal],
      MonoidallyIsomorphic (Z.second ⋙ b) (P) →
      MonoidallyIsomorphic (Z.swappedFirst ⋙ reversedFunctor b) (translations F) := by
  let := RestrictAction.action F M
  intro b _ h
  obtain ⟨t,ht⟩ := h
  let e : Z.swappedFirst ⋙ reversedFunctor b ≅ translations F :=
    NatIso.ofComponents (fun c => (t.app (mop c)).mop)
      (fun g => congrArg Quiver.Hom.mop (t.hom.naturality g.mop))
  refine ⟨e,?_⟩
  constructor
  · refine (congrArg Quiver.Hom.mop ht.unit).trans ?_
    change _ = 𝟙 _ ≫ (ε (P)).mop
    rw [Category.id_comp]
  · intro c d
    refine (congrArg Quiver.Hom.mop (ht.tensor (mop d) (mop c))).trans ?_
    change _ = _ ≫ 𝟙 _ ≫ (μ (P) (mop d) (mop c)).mop
    rw [Category.id_comp]
    rfl

end CatLib.FiniteFactorization
