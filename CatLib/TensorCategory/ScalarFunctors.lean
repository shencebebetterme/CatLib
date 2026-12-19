/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:44:05 +08:00
-/
module

public import CatLib.TensorCategory.ScalarKernel
public import CatLib.CategoryTheory.Abelian.DeligneVectorDual

/-! # Right exact functors as the finite vector dual of a Deligne product -/

@[expose] public section
noncomputable section
namespace CatLib.FiniteVectorDual
open CategoryTheory Limits MonoidalCategory Opposite
open scoped Classical CategoryTheory.Prod
set_option maxHeartbeats 650000
universe v
variable (k : Type v) [Field k] {C : Type*} [Category.{v} C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
variable {M : Type*} [Category.{v} M] [Abelian M] [Linear k M]
open BifunctorSubstitution
set_option backward.isDefEq.respectTransparency false

variable [FiniteAbelianCategory k C]

variable (C M) in
/-- Send F to (b,m) ↦ Hom(b ⊗ F(m),𝟙)*. -/
def kernelFunctor : RightExactLinearFunctor k M C ⥤ (finiteBilinearValues k C M).FullSubcategory :=
  (finiteBilinearValues k C M).lift
    ((rightExactBilinear k C M (ModuleCat.{v} k)).lift
      ((rightExactLinear k M C).ι ⋙ substitute M (kernelPair k C)) (kernel_exact k))
    (fun F b m => inferInstanceAs (FiniteDimensional k (Module.Dual k (b ⊗ F.obj.obj m ⟶ 𝟙_ C))))

instance kernel_equivalence : (kernelFunctor k C M).IsEquivalence where
  faithful := by unfold kernelFunctor; infer_instance
  full := by unfold kernelFunctor; infer_instance
  essSurj := by
    constructor
    intro H
    obtain ⟨F,⟨e⟩⟩ := of_kernel k H.obj.obj H.obj.property H.property
    exact ⟨F,⟨ObjectProperty.isoMk _ (ObjectProperty.isoMk _ e)⟩⟩

variable {N : Type*} [Category.{v} N] [Abelian N] [Linear k N] [LocallyFinite k N]
    (T : DeligneTensorProduct.{v,v+1} k C M N)

/-- A functor M → C becomes a scalar test on C ⊠ M. -/
def deligneEquivalence : RightExactLinearFunctor k M C ≌ FiniteVectorDual k N :=
  (kernelFunctor k C M).asEquivalence.trans T.finiteRestriction.asEquivalence.symm

/-- Its values on exterior products agree naturally with the scalar kernel. -/
def deligneIso :
    (deligneEquivalence k T).functor ⋙ T.finiteRestriction ≅ kernelFunctor k C M :=
  Functor.isoWhiskerLeft (kernelFunctor k C M) T.finiteRestriction.asEquivalence.counitIso
end CatLib.FiniteVectorDual
