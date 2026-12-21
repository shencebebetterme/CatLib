/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 07:55:59 +08:00
-/
module

public import CatLib.TensorCategory.SchemeAction.Transport

/-! # Equivariantization in regular coordinates -/
@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory Category
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u
open scoped Bimonad
open Bimonad SchemeAction RelativeCenter

namespace SchemeAction
variable (k : Type u) [Field k] {C : Type (u+1)} {D : Type*} [Category.{u} C] [Category.{u} D]
  [FiniteTensorCategory k C] [TensorCategory k D] {F : C ⥤ D}
  [F.Additive] [F.Monoidal] [IsTensorFunctor k F] {L R : D ⥤ C} (a : L ⊣ F) (b : F ⊣ R)

/-- In coregular coordinates, the equivariant objects are algebras for the
monad of the family, with tensor product induced by the diagonal. -/
def RegularEquivariantization (F : C ⥤ D) [F.Monoidal] : Prop :=
  ∃ (H : HopfAlgCat.{u} k) (T : Monad D) (_ : IsBimonad T) (s : Family k H T), Over k F s

include b in
theorem criterion (n : IsNormalTensorFunctor F) (d : DominantBySubobjects F) :
    letI := a.leftAdjointOplaxMonoidal
    RegularEquivariantization k F ↔
      PreservesFiniteLimits a.toMonad.toFunctor ∧ PreservesFiniteColimits a.toMonad.toFunctor ∧
      Cocommutative a.toMonad := by
  let := a.leftAdjointOplaxMonoidal
  constructor
  · rintro ⟨H,T,t,s,w⟩
    exact Over.exact k a s w
  · rintro ⟨p,_,h⟩
    let K := TensorFunctor.kernel k F
    let := K.isMonoidal
    let := K.finiteTensorCategory k
    let := K.isTensorFunctor_inclusion k
    let S := TensorExactSequence.of_kernel n d
    obtain ⟨z,o,_⟩ := construct k a b S p h
    exact ⟨(S.induced k).val,a.toMonad,inferInstance,z,o⟩

include a in
theorem central_perfect (n : IsNormalTensorFunctor F) (d : DominantBySubobjects F) :
    RegularEquivariantization k F ↔
    Central k b ∧ PreservesFiniteLimits L := by
  let := a.leftAdjointOplaxMonoidal
  rw [criterion k a b n d,central_iff_cocommutative k a b n]
  let := TensorFunctor.limits k (F := F)
  let := TensorFunctor.colimits k (F := F)
  let := a.isLeftAdjoint
  constructor
  · rintro ⟨p,_,h⟩
    have : PreservesFiniteLimits (L ⋙ F) := p
    exact ⟨h,preservesFiniteLimits_of_reflects_of_preserves L F⟩
  · rintro ⟨h,p⟩
    exact ⟨inferInstanceAs (PreservesFiniteLimits (L ⋙ F)),
      inferInstanceAs (PreservesFiniteColimits (L ⋙ F)),h⟩

end SchemeAction
end CatLib