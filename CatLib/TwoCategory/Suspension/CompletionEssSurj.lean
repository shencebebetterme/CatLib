/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.CategoryTheory.Bicategory.IdempotentCompletion
public import CatLib.CategoryTheory.Bicategory.Whitehead
public import CatLib.TwoCategory.Reduction.MonadSplits
public import Mathlib.CategoryTheory.Bicategory.Functor.Pseudofunctor

@[expose] public section
/-! # The inclusion into the idempotent completion as an equivalence -/

universe w v u

open CategoryTheory Bicategory MonadBimod IdempotentCompletion
open CategoryTheory.Bicategory.SeparableMonad
open scoped Pseudofunctor.StrongTrans

namespace CatLib.TwoCategory

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, IsIdempotentComplete (a ⟶ b)]

omit [∀ a b : B, IsIdempotentComplete (a ⟶ b)] in
/-- An adjunction whose monad is isomorphic to a monad, with the multiplications matching, is a
splitting of that monad. -/
theorem exists_monadSplitting_of_splitsThrough {a c : B} (p : a ⟶ a) [MonObj p]
    (h : SplitsThrough p (monadMul p) c) :
    ∃ (l : a ⟶ c) (r : c ⟶ a) (S : MonadSplitting p l r), IsSplitEpi S.adj.counit := by
  obtain ⟨l, r, adj, ⟨s, hs⟩, ψ, hψ⟩ := h
  have hψ' : adj.monadMulHom ≫ ψ.hom = ψ.hom ▷ (l ≫ r) ≫ p ◁ ψ.hom ≫ monadMul p := hψ
  exact ⟨l, r,
    { adj := adj
      ψ := ψ
      unit_ψ := adj.unit_comp_hom_of_monadMulHom_comp_hom ψ hψ'
      mul_ψ := by simpa [Bicategory.Adjunction.monadMulHom] using hψ' }, IsSplitEpi.mk' ⟨s, hs⟩⟩

end CatLib.TwoCategory
