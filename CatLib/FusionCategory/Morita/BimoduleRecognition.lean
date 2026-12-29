/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:04:46 +08:00
-/
module

public import CatLib.FusionCategory.Deligne.Small
public import CatLib.FusionCategory.Morita.EnvelopingRecovery
public import CatLib.TensorCategory.Module.BimoduleSectionRestriction

/-! # Recognition of semisimple bimodules by their central pairs

An equivalence of bimodule endofunctor categories over the two central
actions determines the bimodule category up to equivalence. The
enveloping category may be chosen independently of the bimodules.

See Kong–Zheng, *The center functor is fully faithful*, §3, and
quantum-topology R965 (4934c65).
-/

@[expose] public section
namespace CatLib.FiniteSemisimpleBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
open FusionCenter TensorCategory
attribute [local instance] endofunctorMonoidalCategory monoidalOppositeLeftAction
  MultifusionCategory.reverseTensor linearModule rightAdd
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000
set_option maxRecDepth 4300
set_option synthInstance.maxSize 3072
universe v
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {C D : Type v} [Category.{v} C] [Category.{v} D]
    [MultifusionCategory k C] [MultifusionCategory k D]
    (M N : FiniteSemisimpleBimoduleCategory.{v,v} k C D)

/-- The center construction reflects equivalence on nonzero
semisimple bimodules between indecomposable multifusion categories.
Only the source bimodule needs to be known nonzero. -/
theorem equivalent_of_centerPair
    (hc : IsIndecomposableMultitensorCategory C) (hd : IsIndecomposableMultitensorCategory D)
    (s : M.carrier) (nz : ¬ IsZero s)
    (H : (BimoduleFunctor C D M.carrier M.carrier)ᴹᵒᵖ ⥤ (BimoduleFunctor C D N.carrier N.carrier)ᴹᵒᵖ)
    [H.Monoidal] [H.Additive] [H.Linear k] [H.IsEquivalence]
    (w : MonoidallyIsomorphic N.centerPair (M.centerPair ⋙ mapEquivalence H)) :
    Nonempty (BimoduleCategoryEquivalence C D M.carrier N.carrier) := by
  obtain ⟨nc, nd⟩ := M.units_nonzero s nz
  obtain ⟨E, _, _, J, mon, p⟩ := exists_multifusionDeligne k C Dᴹᵒᵖ
  obtain ⟨_, _, ⟨q⟩⟩ := M.exists_envelopingPresentation p
  obtain ⟨_, _, ⟨r⟩⟩ := N.exists_envelopingPresentation p
  let (X : C) : Projective X := projective_of_semisimple (IsMultifusionCategory.semisimple k) _
  let (Y : Dᴹᵒᵖ) : Projective Y := projective_of_semisimple (IsMultifusionCategory.semisimple k) _
  let (Z : E) : Projective Z := projective_of_semisimple (IsMultifusionCategory.semisimple k) _
  let T : DeligneTensorProduct.{v,v} k C Dᴹᵒᵖ E := p.universal
  let : T.tensor.obj.Monoidal := mon
  exact (EnvelopingAction.recover T M N q r H p hc hd nc nd w).map
    (LineatorRestriction.bimoduleEquivalence J q r)

end CatLib.FiniteSemisimpleBimoduleCategory
