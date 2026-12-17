/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 21:58:13 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.EssentialImageDescent
public import CatLib.TensorCategory.Module.DoubleDualFull
public import CatLib.TensorCategory.Module.DualCokernel
public import CatLib.TensorCategory.Module.FaithfulAction

/-! # Double centralizer for a faithful module category (EGNO 7.12.11)

Use the rank-one functors of the double centralizer argument, with the
left module adjoint H of a faithful orbit as coefficient functor. The
counit gives a presentation H(s₁) → H(s₀) → 𝟙. This replaces a splitting
of the unit, which need not exist outside the semisimple case.
-/

@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

section
variable {k : Type*} [Field k] {A M : Type*} [Category* A] [MonoidalCategory A]
    [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction A M]
    [∀ X : A, (actionLeft M X).Additive]
    {E : Type*} [Category* E] [Abelian E]
local notation "D" => DualModuleCategory A M k

/-- To check right exactness into a dual category, it suffices to compute
the cokernels at each object. -/
theorem preservesCokernels_of_evaluation (G : E ⥤ D) [G.PreservesZeroMorphisms]
    (h : ∀ m : M, PreservesFiniteColimits (G ⋙ actionRight D m))
    {X Y : E} (f : X ⟶ Y) : PreservesColimit (parallelPair f 0) G := by
  let c := CokernelCofork.ofπ (cokernel.π f) (cokernel.condition f)
  have hc : IsColimit c := cokernelIsCokernel f
  refine preservesColimit_of_preserves_colimit_cocone hc ?_
  refine (c.isColimitMapCoconeEquiv G).symm ?_
  refine isColimitOfPointwise (c.map_condition G) ?_
  intro m
  let := h m
  exact c.mapIsColimit hc (G ⋙ actionRight D m)

end

variable (k : Type*) [Field k] {C M : Type*} [Category* C] [Abelian C] [Linear k C]
    [MonoidalCategory C] [RigidCategory C]
    [Category* M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k]
local notation "D" => DualModuleCategory C M k
local notation "DD" => DualModuleCategory (DualModuleCategory C M k) M k
local notation "K" => doubleDualAction k C M

local instance translation_zero : (K).PreservesZeroMorphisms := by
  let (m : M) : (actionRight C m).Additive := Functor.additive_of_preserves_binary_products _
  infer_instance

/-- Translation by the acting category preserves cokernels. -/
theorem doubleDualAction_preservesCokernel {X Y : C} (f : X ⟶ Y) :
    PreservesColimit (parallelPair f 0) (K) :=
  preservesCokernels_of_evaluation (K) (fun m => inferInstanceAs (PreservesFiniteColimits (actionRight C m))) f

/-- After postcomposition by any object of the double dual the pointwise
calculation is still right exact. -/
theorem composite_preservesCokernel (F : DD) {X Y : C} (f : X ⟶ Y) :
    PreservesColimit (parallelPair f 0) ((K) ⋙ tensorLeft F) := by
  apply preservesCokernels_of_evaluation
  intro m
  let : PreservesFiniteColimits F.unmop.obj.toFunctor := F.unmop.property.1
  exact inferInstanceAs (PreservesFiniteColimits (actionRight C m ⋙ F.unmop.obj.toFunctor))

variable [MonoidalPreadditive C] [IsMultitensorCategory k C] [FiniteAbelianCategory k C]

/-- Translations generate the double dual under cokernels. The two
presenting translations are supplied by the rank-one comparison. -/
theorem doubleDualEssSurjOfFaithfulOrbit (m : M) [(actionRight C m).Faithful] :
    (K).EssSurj where
  mem_essImage F := by
    let H := orbitLeftAdjoint (C := C) k m
    let G := (K) ⋙ tensorLeft F
    let := (doubleDualFullyFaithfulOfFaithfulOrbit (C := C) k m).full
    let {X Y : C} (f : X ⟶ Y) := doubleDualAction_preservesCokernel (M := M) k f
    let {X Y : C} (f : X ⟶ Y) := composite_preservesCokernel k F f
    have h : (K).essImage (G.obj (𝟙_ C)) :=
      mem_essImage_of_covering_family (K) ((K) ⋙ tensorLeft F) H.obj.toFunctor.obj
        (fun X => ⟨X ⊙ₗ m, orbitCounit k m X, inferInstance⟩)
        (fun s => ⟨_, ⟨rankOneComparison H s F⟩⟩) (𝟙_ C)
    obtain ⟨X, ⟨a⟩⟩ := h
    exact ⟨X, ⟨a ≪≫ whiskerLeftIso F (doubleDualUnitIso k C M).symm ≪≫ ρ_ F⟩⟩

/-- EGNO 7.12.11. For a faithful action the canonical strong monoidal
functor is an equivalence. The proof works over an arbitrary field and
does not need finiteness or projective exactness of M. -/
theorem doubleDualIsEquivalenceOfFaithful (hf : IsFaithfulModuleCategory C M) :
    (K).IsEquivalence := by
  obtain ⟨m, hm⟩ := hf.exists_faithful_actionRight k
  let ff := doubleDualFullyFaithfulOfFaithfulOrbit (C := C) k m
  let := ff.faithful
  let := ff.full
  let := doubleDualEssSurjOfFaithfulOrbit (C := C) k m
  exact {}

end CatLib.DualModuleCategory
