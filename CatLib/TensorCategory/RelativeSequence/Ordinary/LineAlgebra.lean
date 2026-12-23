/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 20:46:47 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.Ordinary.Extension
public import CatLib.TensorCategory.RelativeSequence.SliceAlgebra
public import CatLib.TensorCategory.Module.InternalHomEmbedding
public import CatLib.TensorCategory.Module.FiberVecEquivalence
public import CatLib.TensorCategory.Factorization.FiberModules

/-! # The quotient module as modules over the image of the algebra of the line -/

@[expose] public section
noncomputable section
namespace CatLib.TensorExactSequence
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical CatLib.FiniteVectorSpaces
open FiniteTensorCategory RelativeSequence
attribute [local instance] Abelian.hasFiniteBiproducts regularLinearModuleCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
set_option quotPrecheck false
universe u
variable (k : Type u) [Field k] [IsAlgClosed k] {A B C : Type (u+1)}
    [Category.{u} A] [Category.{u} B] [Category.{u} C]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    {i : A ⥤ B} [i.Monoidal] [i.Additive] [IsTensorFunctor k i]
    {F : B ⥤ C} [F.Monoidal] [F.Additive] [IsTensorFunctor k F] (s : TensorExactSequence i F)

namespace Ordinary
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
attribute [local instance] idTensor sub finite inc
local notation "T" => tensorKernel (𝟭 C)
local notation "J" => (T).ι
local notation "K" => (T).FullSubcategory
local notation "E" => (units k C).vectors k
local notation "P" => s.vectors k
local notation "G" => i ⋙ F
local notation "R" => restrict k s
open ExteriorRight
local notation "S" => (factors k C).product
local notation "a" => RestrictAction.action (R) (K)
local notation "b" => RestrictAction.action F C
local notation "uA" => RestrictAction.linearOfTensorFunctor (R) (K) k
local notation "uB" => RestrictAction.linearOfTensorFunctor F C k
attribute [local instance] tensor

open FiniteFactorization FiniteFiberFunctor ModuleInternalHom

/-- In any ordinary exact sequence the quotient, with the action through
the quotient functor, is presented by the image of the internal end of
the line for any prescribed realization of the kernel fiber. -/
theorem modules_of_iso (D : FiniteFiberFunctor k A)
    (e : letI := s.fiberMonoidal k
         MonoidallyIsomorphic D.toFiber.F (TensorExactSequence.fiber k (i:=i) (F:=F)))
    {H : A} (t : ModuleInternalHom A (Vec.line D) (Vec.line D) H) :
    letI := (b)
    Nonempty (ModuleEquivalence B C (RightModules (i.mapMon.obj (endAlgebra t)).X)) := by
  let := (TensorFunctor.kernel k (𝟭 C)).rigidCategory
  let := (a)
  let := (uA)
  let := (b)
  let := (uB)
  let := s.full
  let := s.fiberMonoidal k
  let V : FiberFunctor k A := ⟨TensorExactSequence.fiber k (i:=i) (F:=F),s.isFiber k⟩
  have eq : D ≈ (P) := (D.toFiber_rel_iff (P)).mp
    (e.trans (MonoidallyIsomorphic.symm V.toFinite_toFiber))
  obtain ⟨U,_⟩ := (vecEquivalence_iff D (P)).mp eq
  let L := U.trans (coordinates k s).inverse
  let : L.toFunctor.LeftLinear A := L.linear
  let : L.toFunctor.Additive := Functor.additive_of_preserves_binary_products _
  have nz : ¬ IsZero (L.toFunctor.obj (Vec.line D)) := by
    intro z
    apply Vec.nonzero D
    apply (IsZero.iff_id_eq_zero _).mpr
    apply L.toFunctor.map_injective
    rw [L.toFunctor.map_id,L.toFunctor.map_zero,(IsZero.iff_id_eq_zero _).mp z]
  obtain ⟨h,tr⟩ := relative k s
  have r := slice_modules i (S) (marking k s) (embed L.toFunctor t) tr.extends_action
    h (transitive k s) nz
  rw [embed_algebra] at r
  exact r

theorem line_modules :
    letI := (b)
    Nonempty (ModuleEquivalence B C (RightModules (i.mapMon.obj (lineAlgebra (P))).X)) := by
  let := s.fiberMonoidal k
  let V : FiberFunctor k A := ⟨TensorExactSequence.fiber k (i:=i) (F:=F),s.isFiber k⟩
  exact modules_of_iso k s (P) V.toFinite_toFiber (lineHom (P) (Vec.line (P)))

end Ordinary
end CatLib.TensorExactSequence
