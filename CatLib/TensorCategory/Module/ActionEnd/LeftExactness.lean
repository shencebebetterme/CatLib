/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 14:13:00 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.Coend
public import CatLib.TensorCategory.Module.ActionEnd.Dominance
public import CatLib.TensorCategory.Module.Dimension.Normalization
public import CatLib.CategoryTheory.Abelian.FrobeniusRex
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves

/-! # Exactness and faithfulness of the left adjoint of the action -/

@[expose] public section
noncomputable section
namespace CatLib.ActionEnd
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits Category
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
universe v
variable (k : Type v) [Field k] {C M : Type*} [Category.{v} C] [Category.{v} M]
    [FiniteTensorCategory k C] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [FiniteAbelianCategory k M]
    (ex : IsExactModuleAction C M)
local notation "R" => RightExactLinearFunctor k M M

include ex in
theorem endofunctor_frobenius (G : RightExactLinearFunctor k M M) :
    Projective G ↔ Injective G :=
  ProjectiveEvaluation.rex_frobenius k
    (fun X => (exactModule_projective_iff_injective k ex X).mpr)
    (fun X => (exactModule_projective_iff_injective k ex X).mp) G

include ex in
theorem injective_action (split : IsSplit k M) (I : C) [Injective I] :
    Injective ((action k C M).obj I) := by
  let := FiniteAbelianCategory.projective_of_injective k
    (fun (X : C) _ => injective_of_projective X) I
  exact (endofunctor_frobenius k ex _).mp (projective_action k C M split ex I)

variable [IsAlgClosed k] {L : RightExactLinearFunctor k M M ⥤ C} (a : L ⊣ action k C M)

include ex a in
/-- Theorem 3.5(a). -/
theorem left_exact : PreservesFiniteLimits L ∧ PreservesFiniteColimits L := by
  let := ProjectiveEvaluation.abelian k M M
  let := a.isLeftAdjoint
  let := a.left_adjoint_additive
  let : EnoughInjectives C := ⟨fun X => by
    obtain ⟨J,i,h⟩ := FiniteAbelianCategory.exists_injective_hull k X
    exact ⟨J,h.injective,i,h.mono⟩⟩
  let : (action k C M).PreservesInjectiveObjects :=
    ⟨fun {I} _ => injective_action k ex (split_of_isAlgClosed M k) I⟩
  let := Functor.preservesMonomorphisms_of_adjunction_of_preservesInjectiveObjects a
  let := Functor.preservesHomology_of_preservesMonos_and_cokernels L
  exact ⟨Functor.preservesFiniteLimits_of_preservesHomology L,inferInstance⟩

variable (t : TransitiveAction C M)
include t

/-- Every object embeds into a projective. The latter splits off an action
functor by dominance, so the universal map to an action functor is monic. -/
theorem unit_mono (G : RightExactLinearFunctor k M M) : Mono (a.unit.app G) := by
  let := ProjectiveEvaluation.abelian k M M
  let := ProjectiveEvaluation.finiteAbelian k M M
  obtain ⟨P,i,hp,hi⟩ := FiniteAbelianCategory.mono_projective k
    (fun X => (endofunctor_frobenius k (ModuleWeight.exact k t) X).mp) G
  let e := (adj k C M).counit.app P
  let : Epi e := counit_epi k (adj k C M) t P
  let j := Projective.factorThru (𝟙 P) e
  obtain ⟨f,hf⟩ := (a.homEquiv G _).surjective (i ≫ j)
  rw [Adjunction.homEquiv_unit] at hf
  exact mono_of_mono_fac (show a.unit.app G ≫ (action k C M).map f ≫ e = i by
    rw [← assoc,hf,assoc,show j ≫ e = 𝟙 _ from Projective.factorThru_comp _ _,comp_id])

include a in
/-- Theorem 3.5(b). -/
theorem left_faithful : L.Faithful where
  map_injective {X Y} f g e := by
    let := unit_mono k a t Y
    apply (cancel_mono (a.unit.app Y)).mp
    exact (a.unit.naturality f).trans ((congrArg
      (fun z => a.unit.app X ≫ (action k C M).map z) e).trans (a.unit.naturality g).symm)

omit t in
include ex in
/-- Both assertions, for the chosen coend functor and the original hypotheses. -/
theorem coend_exact_faithful :
    PreservesFiniteLimits (left k C M) ∧ PreservesFiniteColimits (left k C M) ∧
      (IsIndecomposableModuleCategory k C M → (left k C M).Faithful) := by
  obtain ⟨l,r⟩ := left_exact k ex (leftAdj k C M)
  exact ⟨l,r,fun h => left_faithful k (leftAdj k C M) (h.transitive k ex)⟩

end CatLib.ActionEnd
