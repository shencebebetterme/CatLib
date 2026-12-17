/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:48:39 +08:00
-/
module

public import CatLib.TensorCategory.Module.ExactCenter
public import CatLib.TensorCategory.Module.MoritaWitness

/-! # Braided Morita invariance without semisimplicity

For a faithful Morita witness, (7.50) and its regular-module instance
each reverse the braiding. Comparing them via the witness thus gives a
braiding-preserving equivalence. This proves the forward implication of
EGNO 8.12.3 for finite tensor categories.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k]

/-- A comparison with the dual of a faithful module category induces a
linear braided equivalence of centers. Neither tensor unit need be simple. -/
def MoritaDualEquivalence.braidedCenterEquivalenceOfFaithful
    {C B M : Type*} [Category* C] [FiniteMultitensorCategory k C]
    [Category* B] [MultitensorCategory k B] [Category* M] [Abelian M]
    [Linear k M] [MonoidalLeftAction C M] [LinearModuleCategory C M k]
    (e : MoritaDualEquivalence (C := C) (D := B) k M) (hf : IsFaithfulModuleCategory C M) :
    LinearBraidedEquivalence k (Center C) (Center B) := by
  let (X : B) : (actionRight B X).Additive := inferInstanceAs (tensorRight X).Additive
  let (X : B) : (actionRight B X).Linear k := inferInstanceAs ((tensorRight X).Linear k)
  let := DualModuleCategory.regularDoubleDualIsEquivalence k B
  let a := DualModuleCategory.centerEquivalenceOfFaithful k hf
  let b := DualModuleCategory.centerEquivalence k B B
  let r := regularMoritaDualEquivalence k B
  let p := (FusionCenter.linearMapEquivalence (k := k) e.equiv.functor).symm.trans
    (FusionCenter.linearMapEquivalence (k := k) r.equiv.functor)
  let q := p.reverse
  letI := reverseBraiding (Center (DualModuleCategory C M k))
  letI := reverseBraiding (Center (DualModuleCategory B B k))
  exact (a.trans q).trans b.symm

universe uM vM

/-- EGNO 8.12.3, forward direction. A Morita witness is automatically
faithful for tensor categories, so there is no separate assumption on it. -/
theorem AreCategoricallyMoritaEquivalent.equivalentCentersOfFiniteTensor
    {C B : Type*} [Category* C] [FiniteTensorCategory k C] [Category* B] [TensorCategory k B]
    (h : AreCategoricallyMoritaEquivalent.{uM,vM} k C B) :
    HaveEquivalentCenters k C B := by
  obtain ⟨M, _, _, _, _, _, _, ⟨e⟩⟩ := h
  let E := e.braidedCenterEquivalenceOfFaithful e.faithful
  refine ⟨E.equiv, ⟨E.braided⟩, ?_⟩
  intro X Y r f g t w
  have ht : t = r • f + g := Center.ext _ _ w
  rw [ht, E.equiv.functor.map_add, E.equiv.functor.map_smul]
  rfl

end CatLib
