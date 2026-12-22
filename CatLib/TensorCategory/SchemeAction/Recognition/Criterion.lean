/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 09:03:05 +08:00
-/
module

public import CatLib.TensorCategory.SchemeAction.Recognition.AllParameters
public import CatLib.TensorCategory.SchemeAction.Recognition.Sufficiency
public import CatLib.TensorCategory.SchemeAction.Criterion

/-! # Equivariantization by a finite group scheme -/
@[expose] public section
noncomputable section
namespace CatLib.SchemeAction
open CategoryTheory Limits MonoidalCategory Bimonad
open scoped Bimonad
open Recognition
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
universe u
variable (k : Type u) [Field k] {C : Type (u+1)} {D : Type*} [Category.{u} C] [Category.{u} D]
  [FiniteTensorCategory k C] [FiniteTensorCategory k D]

/-- An ordinary linear module action with the tensor and unit comparisons
written in functional coordinates, together with an equivariant lift of F.
The comparison functor uses the cofree-module presentation of §3.2. -/
def ByModules (F : C ⥤ D) [F.Monoidal] : Prop :=
  ∃ (H : HopfAlgCat.{u} k) (_ : FiniteDimensional k H) (_ : IsMulCommutative H)
    (_ : MonoidalLeftAction (FiniteModuleRep k H) D) (_ : LinearModuleCategory (FiniteModuleRep k H) D k)
    (d : Tests k H D) (r : Lift k H F),
      d.Coherent ∧ r.comparison.IsEquivalence ∧ Preserves r d

variable {F : C ⥤ D} [F.Additive] [F.Monoidal] [IsTensorFunctor k F]
  {L R : D ⥤ C} (a : L ⊣ F) (b : F ⊣ R)

include b in
/-- Bruguières–Natale, Theorem 3.5. The action produced in the reverse
implication uses the coordinate Hopf algebra of the original kernel. -/
theorem module_criterion (n : IsNormalTensorFunctor F) (d : DominantBySubobjects F) :
    letI := a.leftAdjointOplaxMonoidal
    ByModules k F ↔
      PreservesFiniteLimits a.toMonad.toFunctor ∧ PreservesFiniteColimits a.toMonad.toFunctor ∧
      Cocommutative a.toMonad := by
  let := a.leftAdjointOplaxMonoidal
  constructor
  · rintro ⟨H,f,c,m,l,w,r,_,e,t⟩
    exact necessary r w t a
  · rintro ⟨p,_,h⟩
    let K := TensorFunctor.kernel k F
    let := K.isMonoidal
    let := K.finiteTensorCategory k
    let := K.isTensorFunctor_inclusion k
    let S := TensorExactSequence.of_kernel n d
    obtain ⟨s,_,_⟩ := construct k a b S p h
    let := s.finite
    let := s.onModules
    let := TensorFunctor.colimits k (F := F)
    let := TensorFunctor.monadic a
    exact ⟨(S.induced k).val,s.finite,s.comm,s.onModules,s.linearModule,
      tests s,Recognition.lift a s,coherent s,effective a s,preserves a s⟩

include a b in
theorem byModules_iff_regular (n : IsNormalTensorFunctor F) (d : DominantBySubobjects F) :
    ByModules k F ↔ RegularEquivariantization k F :=
  (module_criterion k a b n d).trans (SchemeAction.criterion k a b n d).symm

end CatLib.SchemeAction