/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 23:11:02 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.RegularImage
public import CatLib.TensorCategory.RelativeSequence.Ordinary.Extension
public import CatLib.CategoryTheory.Abelian.SimpleEquivalence

/-! # Testing the regular class on the ordinary vector-space module

Given an ordinary exact sequence, restrict the kernel to its unit
subcategory. The module of vector spaces stays indecomposable and exact.
The new relative index is the dimension of the old kernel.
-/

@[expose] public section
noncomputable section
namespace CatLib.RelativeSequence
open CategoryTheory Limits MonoidalCategory MonoidalLeftAction
open scoped MonoidalLeftAction Classical CatLib.FiniteVectorSpaces
open FiniteTensorCategory ModuleWeight TensorExactSequence TensorExactSequence.Ordinary
attribute [local instance] Abelian.hasFiniteBiproducts regularLinearModuleCategory
attribute [local instance] slice_full slice_faithful
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option maxRecDepth 4900
set_option synthInstance.maxSize 4096
set_option quotPrecheck false
universe u
variable (k : Type u) [Field k] [IsAlgClosed k]

/-- A dominant instance of (5) with the stated index where the regular
class in Proposition 2.10 has a wrong coefficient on a simple. -/
def ScaleFailure (r : ℝ) : Prop :=
  ∃ (A B C M N : Type (u+1))
    (_ : Category.{u} A) (_ : Category.{u} B) (_ : Category.{u} C)
    (_ : Category.{u} M) (_ : Category.{u} N)
    (_ : FiniteTensorCategory k A) (_ : FiniteTensorCategory k B) (_ : FiniteTensorCategory k C)
    (_ : Abelian M) (_ : Linear k M) (_ : FiniteAbelianCategory k M)
    (_ : Abelian N) (_ : Linear k N) (_ : FiniteAbelianCategory k N)
    (_ : MonoidalLeftAction A M) (_ : LinearModuleCategory A M k)
    (_ : MonoidalLeftAction B N) (_ : LinearModuleCategory B N k)
    (i : A ⥤ B) (_ : i.Monoidal) (_ : i.Additive) (_ : IsTensorFunctor k i) (_ : i.Full)
    (T : DeligneTensorProduct.{u,u+1} k C M N) (d : M → ℝ) (w : N → ℝ) (m : M),
    ExteriorTranslations i T ∧ Surjective B T ∧
    IsExactModuleAction A M ∧ IsIndecomposableModuleCategory k A M ∧ TransitiveAction B N ∧
    Normalized k A d ∧ Normalized k B w ∧ Simple m ∧
    globalFPDim k B / (globalFPDim k A * globalFPDim k C) = r ∧
    w ((slice T).obj m) ≠ r * d m

namespace ScaleFailure
variable {A B C : Type (u+1)} [Category.{u} A] [Category.{u} B] [Category.{u} C]
    [FiniteTensorCategory k A] [FiniteTensorCategory k B] [FiniteTensorCategory k C]
    {i : A ⥤ B} [i.Monoidal] [i.Additive] [IsTensorFunctor k i]
    {F : B ⥤ C} [F.Monoidal] [F.Additive] [IsTensorFunctor k F] (s : TensorExactSequence i F)
attribute [local instance] idTensor sub finite inc Ordinary.tensor
local notation "K" => (tensorKernel (𝟭 C)).FullSubcategory
local notation "D₀" => (tensorKernel (𝟭 A)).FullSubcategory
local notation "J" => (tensorKernel (𝟭 A)).ι ⋙ i
local notation "S" => (factors k C).product

include s in
theorem of_ordinary (hne : globalFPDim k A ≠ 1) : ScaleFailure k (globalFPDim k A) := by
  let := s.full
  let := (TensorFunctor.kernel k (𝟭 A)).rigidCategory
  let := IsTensorFunctor.compose k (tensorKernel (𝟭 A)).ι i
  let := (TensorFunctor.kernel k (𝟭 C)).rigidCategory
  let := RestrictAction.action F C
  let := RestrictAction.linearOfTensorFunctor F C k
  have h (X : D₀) : kernel B (S) ((J).obj X) := by
    let := RestrictAction.action (Ordinary.restrict k s) (K)
    let := RestrictAction.linearOfTensorFunctor (Ordinary.restrict k s) (K) k
    exact ((Ordinary.relative k s).1.2.2 _).mp (i.obj_mem_essImage X.obj)
  let := ExteriorRight.subAction (J) (S) h
  let := ExteriorRight.subLinear (J) (S) h
  let mark : letI := RestrictAction.action (J) C; (slice (S)).LeftLinear (D₀) := by
    let := RestrictAction.action (J) C
    exact StableImage.inclusion (show StableImage.Stable (D₀) (slice (S)) from h)
  obtain ⟨L,⟨_⟩,⟨p⟩⟩ := Ordinary.translations k (F := F)
  have tr := exterior_of_slice (i := J) L mark
    (Functor.currying.unitIso.app _ ≪≫ Functor.curry.mapIso p)
  let V := (units k C).vectors k
  let : V.F.IsEquivalence := Ordinary.equivalence k C
  let g := V.F.asEquivalence
  have ex : IsExactModuleAction (D₀) (K) :=
    fun _ _ m => (g.map_projective_iff _).mp (FiniteVectorSpaces.projective k _)
  have reach (x y : SimpleClass (K)) : ActionReachable (D₀) x y := by
    have eq : x = y := (SimpleClass.equivOfEquivalence g).injective
      (Subsingleton.elim (α := SimpleClass V.Vec) _ _)
    rw [eq]
    exact ActionReachable.refl _
  have ta : TransitiveAction (D₀) (K) := by
    intro m hm n
    obtain ⟨X,f,ep⟩ := ModuleInternalHom.generator_of_reachable k ex reach hm n
    exact ⟨X,_,𝟙 _,f,inferInstance,ep⟩
  have dom := Ordinary.surjective k s
  have tb := tr.extends_action.transitive dom ta
  let := RingCategory.simpleUnit (C := (K)) k
  have nz := Simple.not_isZero (𝟙_ (K))
  obtain ⟨d,a⟩ := exists_normalized k ta ⟨_,nz⟩
  obtain ⟨w,b⟩ := exists_normalized k tb ⟨_,slice_nonzero (T := S) nz⟩
  have dim : globalFPDim k (D₀) = 1 :=
    mul_right_cancel₀ (QuasiTensorStructure.global_dimension_pos (D := A) k).ne'
      (((units k A).dimension k).symm.trans (one_mul _).symm)
  have eq : globalFPDim k B / (globalFPDim k (D₀) * globalFPDim k C) = globalFPDim k A := by
    rw [s.dimension k,dim,one_mul,mul_div_cancel_right₀ _
      (QuasiTensorStructure.global_dimension_pos (D := C) k).ne']
  refine ⟨(D₀),B,C,(K),C,
    inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,inferInstance,
    (J),inferInstance,inferInstance,inferInstance,inferInstance,(S),d,w,𝟙_ (K),
    tr,dom,ex,ta.indecomposable k,tb,a,b,inferInstance,eq,?_⟩
  have test := tr.extends_action.printed_coefficient_iff ta tb a b nz
  rw [eq] at test
  exact mt test.mp hne

end ScaleFailure
end CatLib.RelativeSequence
