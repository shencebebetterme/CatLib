/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 22:18:36 +08:00
-/
module

public import CatLib.TensorCategory.Module.MoritaTwoEquivalence
public import CatLib.TensorCategory.Module.MoritaSymmetry
public import CatLib.TensorCategory.Module.MoritaEndComparison

/-! # Composing Morita witnesses (EGNO 7.12.18)

The proof in the book regards an algebra in A-bimodules as an algebra
in the original category. We carry out the same change at the level of
module categories using 7.12.16. The equivalence on endofunctors keeps
the composition tensor, which implements the identification of the two
categories of bimodules in the book's proof.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaDualEquivalence
open CategoryTheory MonoidalCategory MonoidalOpposite
open DualModuleCategory
set_option backward.isDefEq.respectTransparency false

universe u v
variable {k : Type*} [Field k] {C M : Type u} [Category.{u} C] [FiniteMultitensorCategory k C]
    [Category.{u} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [FiniteAbelianCategory k M]
    {D L : Type*} [Category* D] [Abelian D] [Linear k D] [MonoidalCategory D]
    [Category* L] [Abelian L] [Linear k L] [MonoidalCategory L]

local notation "B" => (DualModuleCategory C M k)ᴹᵒᵖ

set_option maxHeartbeats 2000000 in
/-- Transport the second module along the first witness and use
essential surjectivity on modules followed by local equivalence. -/
theorem transOfFaithful {R : Type v} [Category.{u} R] [Abelian R] [Linear k R]
    [MonoidalLeftAction D R] [LinearModuleCategory D R k] [FiniteAbelianCategory k R]
    (e : MoritaDualEquivalence (C := C) (D := D) k M)
    (exactM : IsExactModuleAction C M) (faithful : IsFaithfulModuleCategory C M)
    (t : MoritaDualEquivalence (C := D) (D := L) k R) (exactR : IsExactModuleAction D R) :
    AreCategoricallyMoritaEquivalent.{max u v,u} k C L := by
  let d := reverseFiniteMultitensorOfExact k exactM
  let : RigidCategory B := d.rigid
  let := e.reverseEquivalence.inverseMonoidal
  let r := e.reverseEquivalence.inverse
  let : r.Additive := Functor.additive_of_preserves_binary_products _
  let := RestrictAction.action r R
  let lin := RestrictAction.linear (M := R) r k
  let t' := t.restrictAlong r
  obtain ⟨N, catN, abN, kN, actN, finN, linN, exactN, ⟨T⟩⟩ :=
    moritaEssentiallySurjective k exactM faithful R lin (RestrictAction.exact r exactR)
  let := RightExactModuleFunctor.abelian k C M N
  let := precompositionLinearModuleCategory k exactM exactN
  let : T.toFunctor.Linear k := ModuleFunctor.linearOfAction k T.toModuleFunctor
  let t'' := t'.transport T
  let H := moritaHomEquivalence k M exactM exactN exactN faithful
  let : H.functor.Monoidal := moritaHom_monoidal k M exactN
  let : H.functor.Linear k := moritaHom_linear k M exactN exactN
  exact ⟨N, catN, abN, kN, actN, linN, exactN, ⟨ofEndComparison H t''⟩⟩

end CatLib.MoritaDualEquivalence

namespace CatLib.AreCategoricallyMoritaEquivalent
open CategoryTheory MonoidalCategory

universe u v

/-- EGNO 7.12.18, transitivity. No fusion or characteristic assumption is needed.
The last tensor category need not be assumed finite. -/
theorem trans_of_finiteTensor {k : Type*} [Field k] {C : Type u}
    [Category.{u} C] [FiniteTensorCategory k C]
    {D L : Type*} [Category* D] [FiniteTensorCategory k D] [Category* L] [TensorCategory k L]
    (h : AreCategoricallyMoritaEquivalent.{u,u} k C D)
    (g : AreCategoricallyMoritaEquivalent.{v,u} k D L) :
    AreCategoricallyMoritaEquivalent.{max u v,u} k C L := by
  obtain ⟨M, _, _, _, _, linM, finM, exM, hf, ⟨e⟩⟩ := h.exists_finite_faithful
  obtain ⟨R, _, _, _, _, linR, finR, exR, _, ⟨t⟩⟩ := g.exists_finite_faithful
  exact e.transOfFaithful exM hf t exR

end CatLib.AreCategoricallyMoritaEquivalent
