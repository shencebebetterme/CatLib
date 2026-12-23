/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 09:42:43 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence.Ordinary.Extension
public import CatLib.TensorCategory.Factorization.FromTranslations
public import CatLib.TensorCategory.Factorization.OppositeEndpoint

/-! # Factorization of the dual of an ordinary exact sequence -/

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
open MonoidalOpposite
attribute [local instance] FiniteTensorCategory.reverseTensor

variable (C) in
/-- The tensor reverse acts by right multiplication. -/
def rightModel : DualModel k C C Cᴹᵒᵖ := by
  let L := ModuleFunctor.regularDualEquivalence k C
  let : L.functor.Monoidal :=
    inferInstanceAs (ModuleFunctor.regularDualEquivalence k C).functor.Monoidal
  let : L.functor.Additive := by
    constructor
    intro X Y f g
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    change m ◁ (f.unmop + g.unmop) = m ◁ f.unmop + m ◁ g.unmop
    simp
  refine ⟨L,inferInstance,inferInstance,?_⟩
  constructor
  intro X Y f r
  apply Quiver.Hom.unmop_inj
  apply ObjectProperty.hom_ext
  apply ModuleFunctor.Hom.ext
  ext m
  change m ◁ (r • f.unmop) = r • (m ◁ f.unmop)
  simp

/-- The ordinary quotient is the module for duality. The two factors are
the tensor reverse and the dual at the canonical fiber functor. -/
theorem factorization {Q : Type*} [Category.{u} Q] [FiniteTensorCategory k Q]
    (d : DualModel k A (P).Vec Q) :
    letI := (b)
    letI := (uB)
    ∃ (D : Type (u+1)) (_ : Category.{u} D) (_ : FiniteTensorCategory k D)
      (_ : DualModel k B C D)
      (j : Cᴹᵒᵖ ⥤ D) (_ : j.Monoidal) (_ : j.Additive) (_ : IsTensorFunctor k j) (_ : j.Full)
      (q : Q ⥤ D) (_ : q.Monoidal) (_ : q.Additive) (_ : IsTensorFunctor k q) (_ : q.Full),
      FiniteFactorization.Exact (k := k) j q := by
  let := (b)
  let := (uB)
  let := (TensorFunctor.kernel k (𝟭 C)).rigidCategory
  let := (a)
  let := (uA)
  let := s.full
  have ta := transitive k s
  obtain ⟨h,tr⟩ := relative k s
  have tb := tr.extends_action.transitive h.1 ta
  let := RingCategory.simpleUnit (C := C) k
  obtain ⟨D,_,_,w,_⟩ := DualModel.exists_evaluation
    (ModuleWeight.exact k tb) (tb.indecomposable k) ⟨𝟙_ C,Simple.not_isZero _⟩
  exact ⟨D,inferInstance,inferInstance,w,finite_dual_of_models h ta (nonzero k (C := C)) tr
    (d.move (coordinates k s).inverse) w (rightModel k C)⟩

end Ordinary
end CatLib.TensorExactSequence
