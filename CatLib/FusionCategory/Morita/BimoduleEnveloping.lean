/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:01:10 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DeligneProduct.Solvable.Fusion
public import CatLib.FusionCategory.Morita.BimoduleClosure
public import CatLib.TensorCategory.Module.BimodulePairEvaluation
public import CatLib.TensorCategory.DeligneProductBox

/-! # Closedness of the central actions on bimodule endofunctors

Use the enveloping action of a Deligne product of the two multifusion bases
to identify bimodule endofunctors with a module dual. The double
centralizer theorem applies to the whole nonzero semisimple module, with
no indecomposability condition on the module.

See Kong–Zheng, *The center functor is fully faithful*, §3, and
quantum-topology R963 (4934c65).
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteSemisimpleBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open TensorCategory
open scoped MonoidalRightAction
attribute [local instance] endofunctorMonoidalCategory monoidalOppositeLeftAction
attribute [local instance] linearModule rightAdd Abelian.hasFiniteBiproducts
  oppositeEnd_monoidalPreadditive oppositeEnd_monoidalLinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4500
set_option synthInstance.maxSize 2048
universe u v w
variable {k : Type*} [Field k] {C : Type u} {D : Type v} [Category.{w} C] [Category.{w} D]
    [MultifusionCategory k C] [MultifusionCategory k D]
    (M : FiniteSemisimpleBimoduleCategory.{w,w} k C D)

local notation "P" => M.carrier
local notation "B" => (BimoduleFunctor C D P P)ᴹᵒᵖ

section Enveloping
variable {E : Type*} [Category.{w} E] [MultifusionCategory k E]
    {J : C × Dᴹᵒᵖ ⥤ E} [mon : J.Monoidal] (p : IsDeligneProduct k J)

include p in
/-- The joint action on the original module extends to any enveloping
Deligne product, with a monoidal comparison on the exterior pairs. -/
theorem exists_envelopingAction :
    ∃ (G : E ⥤ RightExactLinearFunctor k M.toFinite.carrier M.toFinite.carrier) (_ : G.Monoidal) (_ : G.Additive) (_ : G.Linear k)
      (e : J ⋙ G ≅ M.toFinite.pureAction), e.hom.IsMonoidal :=
  TwoCategory.RTDefect.exists_monoidal_extension p
    (TwoCategory.RTDefect.IsBilinear.of_separate M.toFinite.pureAction)

include p in
/-- A simultaneous presentation of the two actions over any enveloping
Deligne product, with their original interchange. -/
theorem exists_envelopingPresentation :
    ∃ (_ : MonoidalLeftAction E P) (_ : LinearModuleCategory E P k),
      Nonempty (PairInterchange.Presentation (BimoduleCategory.pairInterchange C D P)
        (J ⋙ curriedActionMop E P)) := by
  obtain ⟨G, _, _, _, e, _⟩ := M.exists_envelopingAction p
  let (Z : E) : Projective Z := projective_of_semisimple (IsMultifusionCategory.semisimple k) _
  let : MonoidalLeftAction E P := RightExactLinearFunctor.action k G
  let : LinearModuleCategory E P k := RightExactLinearFunctor.linearModule_of_projective k G
  exact ⟨inferInstance, inferInstance, ⟨M.toFinite.purePresentation J G e⟩⟩

include p in
/-- The module dual for the enveloping action is monoidally equivalent
to bimodule endofunctors with functional composition. -/
theorem exists_envelopingDual :
    ∃ (_ : MonoidalLeftAction E P) (_ : LinearModuleCategory E P k)
      (F : DualModuleCategory E P k ⥤ B) (_ : F.Monoidal) (_ : F.Additive) (_ : F.Linear k),
      F.IsEquivalence := by
  obtain ⟨_, _, ⟨q⟩⟩ := M.exists_envelopingPresentation p
  let := MultifusionCategory.reverseTensor k D
  let (X : C) : Projective X := projective_of_semisimple (IsMultifusionCategory.semisimple k) _
  let (Y : Dᴹᵒᵖ) : Projective Y := projective_of_semisimple (IsMultifusionCategory.semisimple k) _
  let (Z : E) : Projective Z := projective_of_semisimple (IsMultifusionCategory.semisimple k) _
  let T : DeligneTensorProduct.{w,w} k C Dᴹᵒᵖ E := p.universal
  let : T.tensor.obj.Monoidal := mon
  let F := T.dualToBimodule q
  exact ⟨inferInstance, inferInstance, F, inferInstance, inferInstance, inferInstance,
    T.dualToBimodule_isEquivalence q M.endofunctor_rightExact⟩

end Enveloping

/-- A nonzero bimodule detects nonzero tensor units on both sides. -/
theorem units_nonzero (s : M.carrier) (nz : ¬ IsZero s) :
    ¬ IsZero (𝟙_ C) ∧ ¬ IsZero (𝟙_ D) := by
  have nc : ¬ IsZero (𝟙_ C) := by
    let : (actionRight C s).Additive := rightExactFunctor_le_additiveFunctor _ _ _ (M.leftAt s).1
    exact fun h => nz (((actionRight C s).map_isZero h).of_iso (λₗ[C] s).symm)
  have nd : ¬ IsZero (𝟙_ D) := by
    let H := MonoidalRightAction.actionLeft D s
    let : H.Additive := rightExactFunctor_le_additiveFunctor _ _ _ (M.rightAt s).1
    exact fun h => nz ((H.map_isZero h).of_iso (ρᵣ[D] s).symm)
  exact ⟨nc,nd⟩

variable [IsAlgClosed k] [CharZero k]

/-- For every nonzero semisimple bimodule between indecomposable
multifusion categories, the
two canonical central actions exhibit the center of its bimodule
endofunctors as a Deligne product. -/
theorem centerPair_closed
    (hc : IsIndecomposableMultitensorCategory C) (hd : IsIndecomposableMultitensorCategory D)
    (s : M.carrier) (nz : ¬ IsZero s) : IsDeligneProduct k M.centerPair := by
  let := MultifusionCategory.reverseTensor k D
  let := AdmitsMultifusion.ofExisting k C
  let := AdmitsMultifusion.ofExisting k Dᴹᵒᵖ
  let := matCompletionLinear k (LinearProduct k C Dᴹᵒᵖ)
  have p := DeligneProduct.isDeligneProduct_box k C Dᴹᵒᵖ
  let d := p.isMultifusion
  let := d.rigid.some
  let := AdmitsMultifusion.withDuals k (DeligneProduct k C Dᴹᵒᵖ)
  obtain ⟨_, _, F, _, _, _, _⟩ := M.exists_envelopingDual p
  obtain ⟨nc, nd⟩ := M.units_nonzero s nz
  exact M.centerPair_closed_of_moduleDual hc hd nc nd p M.semisimple s nz F

end CatLib.FiniteSemisimpleBimoduleCategory
