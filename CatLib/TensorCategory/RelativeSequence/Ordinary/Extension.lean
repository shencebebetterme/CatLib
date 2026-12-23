/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 09:39:59 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.Ordinary.Coordinates
public import CatLib.TensorCategory.RelativeSequence.TargetExactness
public import CatLib.TensorCategory.Module.EquivariantPrecomposition
public import CatLib.TensorCategory.ExactSequence.Dimension

/-! # An ordinary exact sequence as a relative extension over vector spaces -/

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

omit [IsAlgClosed k] in
theorem transitive :
    letI := (a)
    TransitiveAction A (K) := by
  let := (a)
  exact DualModel.move_transitive (coordinates k s).inverse
    ((FiniteFiberFunctor.Vec.indecomposable (P)).transitive k (FiniteFiberFunctor.Vec.exact (P)))

omit [IsAlgClosed k] in
theorem nonzero : ∃ m : (K), ¬ IsZero m := by
  let := (TensorFunctor.kernel k (𝟭 C)).rigidCategory
  let := RingCategory.simpleUnit (C := (K)) k
  exact ⟨𝟙_ _,Simple.not_isZero _⟩

@[instance_reducible] def marking :
    letI := (a)
    letI := (b)
    letI := RestrictAction.action i C
    (slice (S)).LeftLinear A := by
  let := (a)
  let := (b)
  let := RestrictAction.action i C
  let := inclusion k s
  exact ModuleFunctor.transportLinear A (factors k C).sliceIso.symm

omit [F.Additive] [IsTensorFunctor k F] in
theorem translations :
    letI := (b)
    JointTranslations B (S) := by
  let := (b)
  obtain ⟨L,⟨m⟩,t⟩ := (factors k C).jointTranslations
  exact ⟨L ⋙ RestrictAction.restriction F C C,⟨inferInstance⟩,t⟩

omit [i.Monoidal] [i.Additive] [IsTensorFunctor k i] [FiniteTensorCategory k A] in
include s in
theorem surjective :
    letI := (b)
    letI := (uB)
    Surjective B (S) := by
  let := (b)
  let := (uB)
  let := (functor_exact (B := C) (S)).2.1
  intro Y
  obtain ⟨Z,p,ep⟩ := (factors k C).regular_exact.1 Y
  obtain ⟨X,f,ef⟩ := (DominantBySubobjects.iff_quotients k).mp s.dominant Z
  exact ⟨X,(action C (S)).map f ≫ p,by infer_instance⟩

theorem relative :
    letI := (TensorFunctor.kernel k (𝟭 C)).rigidCategory
    letI := (a)
    letI := (uA)
    letI := (b)
    letI := (uB)
    IsExact i (S) ∧ ExteriorTranslations i (S) := by
  let := (TensorFunctor.kernel k (𝟭 C)).rigidCategory
  let := (a)
  let := (uA)
  let := (b)
  let := (uB)
  let := s.full
  have d := surjective k s
  have r := translations k (F := F)
  obtain ⟨L,⟨_⟩,⟨e⟩⟩ := r
  have tr := exterior_of_slice (i := i) L (marking k s)
    (Functor.currying.unitIso.app _ ≪≫ Functor.curry.mapIso e)
  have ext := tr.extends_action
  have t := transitive k s
  have h : IsExact i (S) :=
    ⟨d,(ext.dimension t (ext.transitive d t) (nonzero k (C := C))).2.mpr (s.dimension k)⟩
  exact ⟨h,tr⟩

end Ordinary
end CatLib.TensorExactSequence
