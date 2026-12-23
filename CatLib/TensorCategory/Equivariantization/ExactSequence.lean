/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 15:13:32 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.RepKernel
public import CatLib.TensorCategory.Equivariantization.OrbitMonad
public import CatLib.Models.FiniteGroupRepresentations.FiniteTensor

/-! # The canonical exact sequence of a finite group action -/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
universe u

/-- Exactness of a linear kernel embedding follows from the image condition. -/
theorem TensorExactSequence.tensor_embedding (k : Type*) [Field k]
    {B C D : Type*} [Category* B] [Category* C] [Category* D]
    [TensorCategory k B] [TensorCategory k C] [TensorCategory k D]
    {i : B ⥤ C} [i.Additive] [i.Monoidal] [i.Linear k]
    {F : C ⥤ D} [F.Additive] [F.Monoidal] [IsTensorFunctor k F]
    (s : TensorExactSequence i F) : IsTensorFunctor k i := by
  let := s.full
  let := s.faithful
  have h : IsTensorSubcategory i.essImage := by
    rw [show i.essImage = tensorKernel F from funext fun X => propext (s.kernel X)]
    exact TensorFunctor.kernel k F
  let := h.abelian
  let := h.preservesFiniteLimits_ι
  let := h.preservesFiniteColimits_ι
  let := preservesFiniteLimits_of_natIso i.toEssImageCompι
  let := preservesFiniteColimits_of_natIso i.toEssImageCompι
  exact { exactSeq := fun _ hs => hs.map_of_exact _ }

namespace EquivariantObject
open CategoricalGroupAction
variable (k G : Type u) [Field k] [Group G] [Finite G] (C : Type*) [Category.{u} C]
    [TensorCategory k C] [CategoricalGroupAction G C] [TensorGroupAction k G C]
local notation "E" => EquivariantObject G C
local notation "U" => EquivariantObject.forget G C

/-- The representation V acts on copies of the tensor unit by its given matrices. -/
abbrev repInclusion := RegularRep.functor k G C ⋙ Center.forget (E)

/-- Corollary 4.22, with the canonical inclusion of representations.
No assumption is made about the characteristic or splitting field. -/
theorem exact_sequence :
    letI := FiniteGroupRepresentations.finiteTensorCategory k G
    letI := isTensorCategory k G C
    letI := TensorCategory.ofExisting k (E)
    TensorExactSequence (repInclusion k G C) (U) ∧ IsTensorFunctor k (repInclusion k G C) ∧
      IsTensorFunctor k (U) := by
  let := FiniteGroupRepresentations.finiteTensorCategory k G
  let := isTensorCategory k G C
  let := TensorCategory.ofExisting k (E)
  let t : IsTensorFunctor k (U) := { exactSeq := fun _ h => h.map_of_exact _ }
  let a := RegularRep.frame k G C
  let ff := a.underlyingFullyFaithful (IsTensorCategory.unit_scalars (k := k) (C := C))
  have s : TensorExactSequence (repInclusion k G C) (U) := by
    refine ⟨?_,?_,ff.full,ff.faithful,a.essImage_iff⟩
    · apply (IsNormalTensorFunctor.iff_left k (inductionAdjunction G C)).mpr
      let := Fintype.ofFinite G
      exact ⟨Fintype.card G, ⟨biproduct.whiskerEquiv (Fintype.equivFin G)
        (fun g => ((𝟙_ (E)).u g).symm)⟩⟩
    · intro X
      exact ⟨(induction G C).obj X, inductionι G X, mono_of_mono_fac (inductionι_π G X)⟩
  exact ⟨s,s.tensor_embedding k,t⟩

section Fusion
open scoped FiniteGroupRepresentations
variable (R : Type*) [Category.{u} R] [FusionCategory k R] [CategoricalGroupAction G R]
    [TensorGroupAction k G R]

/-- The fusion conclusion of Corollary 4.22 holds without algebraic closure. -/
theorem fusion_sequence (h : (Nat.card G : k) ≠ 0) :
    letI := FiniteGroupRepresentations.finiteTensorCategory k G
    letI := isTensorCategory k G R
    letI := TensorCategory.ofExisting k (EquivariantObject G R)
    IsFusionCategory k (FDRep k G) ∧ IsFusionCategory k (EquivariantObject G R) ∧
      TensorExactSequence (repInclusion k G R) (EquivariantObject.forget G R) := by
  let := FiniteGroupRepresentations.finiteTensorCategory k G
  let := isTensorCategory k G R
  let := TensorCategory.ofExisting k (EquivariantObject G R)
  let := Fintype.ofFinite G
  let : NeZero (Nat.card G : k) := ⟨h⟩
  let : NeZero (Fintype.card G : k) := ⟨by rwa [← Nat.card_eq_fintype_card]⟩
  exact ⟨FiniteGroupRepresentations.fusion k G,isFusion k G R,(exact_sequence k G R).1⟩

end Fusion
end EquivariantObject
end CatLib
