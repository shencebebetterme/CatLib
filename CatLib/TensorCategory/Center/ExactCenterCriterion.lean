/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:04:54 +08:00
-/
module

public import CatLib.TensorCategory.Center.Dimension
public import CatLib.TensorCategory.Module.BlockMoritaDualTensor
public import CatLib.TensorCategory.Module.ExactCenterMorita
public import CatLib.TensorCategory.Module.MoritaWitness

/-! # Detecting a Morita comparison by central translations

The numerical and dominance steps in the reverse direction of EGNO 8.12.3
hold for finite tensor categories in arbitrary characteristic. The application
to a transported algebra also requires an exact indecomposable module category.
-/

@[expose] public section
noncomputable section

namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k]
universe u v w
variable {C : Type u} [Category.{v} C] [FiniteTensorCategory k C]

/-- Tensor reversal leaves global Frobenius–Perron dimension unchanged.
Use the dual for the regular action, independently of semisimplicity. -/
theorem FiniteTensorCategory.globalFPDim_reverse :
    letI := FiniteTensorCategory.reverseTensor k C
    globalFPDim k Cᴹᵒᵖ = globalFPDim k C := by
  let := FiniteTensorCategory.reverseTensor k C
  let := regularLinearModuleCategory k (C := C)
  let : Simple (𝟙_ C) := RingCategory.simpleUnit k
  let : Nonempty (SimpleClass C) := ⟨SimpleClass.of (𝟙_ C)⟩
  let r := regularMoritaDualEquivalence k C
  let ex : IsExactModuleAction C C := fun P _ X => projective_tensor_right P X
  let hi := r.indecomposable_of_finiteTensor ex
  let := DualModuleCategory.finiteTensorOfIndecomposable k ex hi
  exact (globalFPDim_equivalence k r.equiv).trans
    (DualModuleCategory.globalFPDim_of_exact k ex hi).symm

namespace DualModuleCategory
variable {M : Type w} [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [Nonempty (SimpleClass M)]
    (ex : IsExactModuleAction C M) (irr : IsIndecomposableModuleCategory k C M)
local notation "D" => DualModuleCategory C M k
local instance canonicalAction_preservesFiniteColimits (X : C) : PreservesFiniteColimits (actionLeft M X) := (actionLeft_exact X).2

include ex irr in
/-- Every equivariant right-exact endofunctor of an indecomposable exact module
category is the quotient of a central translation. -/
theorem exists_epi_centralTranslation (P : D) :
    ∃ (Z : Center C) (p : centralActionObj k Z ⟶ P), Epi p := by
  let := finiteTensorOfIndecomposable k ex irr
  let J := centerAction C M k
  let : J.IsEquivalence := centerActionIsEquivalenceOfFaithful k
    (isFaithfulModuleCategory_of_nonempty k C M)
  obtain ⟨Z, p, hp⟩ := CentralEnd.exists_central_epi k (split_of_isAlgClosed D k) P
  let e := (Center.forget D).mapIso (J.objObjPreimageIso Z)
  exact ⟨J.objPreimage Z, e.hom ≫ p, by infer_instance⟩

include ex irr in
/-- Containing all central translations implies dominance over the exact module dual. -/
theorem dominant_of_exact_centralTranslations {T : Type*} [Category* T] (F : T ⥤ D)
    (h : ∀ Z : Center C, ∃ t : T, Nonempty (centralActionObj k Z ≅ F.obj t)) : IsDominant F := by
  intro P
  obtain ⟨Z, p, hp⟩ := exists_epi_centralTranslation k ex irr P
  obtain ⟨t, ⟨e⟩⟩ := h Z
  exact ⟨t, centralActionObj k Z, e.hom, p, inferInstance, hp⟩

end DualModuleCategory

variable {M : Type w} [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [Nonempty (SimpleClass M)]
    (ex : IsExactModuleAction C M) (irr : IsIndecomposableModuleCategory k C M)
  {B : Type*} [Category* B] [FiniteTensorCategory k B]
local notation "D" => DualModuleCategory C M k
local instance moritaWitnessAction_preservesFiniteColimits (X : C) : PreservesFiniteColimits (actionLeft M X) := (actionLeft_exact X).2

/-- The numerical step in EGNO 8.12.3. Given the exact indecomposable module
and the tensor comparison containing all central translations, an equivalence
of centers implies that the comparison itself is a Morita witness. -/
theorem morita_of_centers_of_exact_centralTranslations
    (E : Center B ≌ Center C) [E.functor.Monoidal] [E.functor.Additive] [E.functor.Linear k]
    (F : Bᴹᵒᵖ ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k]
    (ht : letI := FiniteTensorCategory.reverseTensor k B
          letI := DualModuleCategory.finiteTensorOfIndecomposable k ex irr
          IsTensorFunctor k F)
    (contains : ∀ Z : Center C, ∃ b, Nonempty (DualModuleCategory.centralActionObj k Z ≅ F.obj b)) :
    AreCategoricallyMoritaEquivalent.{w,v} k C B := by
  let := FiniteTensorCategory.reverseTensor k B
  let := DualModuleCategory.finiteTensorOfIndecomposable k ex irr
  let : IsTensorFunctor k F := ht
  have dom := DualModuleCategory.dominant_of_exact_centralTranslations k ex irr F contains
  have eq := (FiniteTensorCategory.globalFPDim_reverse (C := B) k).trans
    ((CentralEnd.globalFPDim_of_center_equivalence k E).trans (DualModuleCategory.globalFPDim_of_exact k ex irr))
  let : F.IsEquivalence := (IsTensorFunctor.surjectiveDimension k F dom).2.mp eq
  let : F.asEquivalence.functor.Monoidal := inferInstanceAs F.Monoidal
  refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ex,
    ⟨{ equiv := F.asEquivalence, linear := ?_ }⟩⟩
  intro X Y r f g m
  change (F.map (r • f.mop + g.mop)).unmop.hom.hom.app m = _
  rw [F.map_add, F.map_smul]
  rfl

end CatLib
