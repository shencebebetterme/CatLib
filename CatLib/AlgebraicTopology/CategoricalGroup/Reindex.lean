/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.AlgebraicTopology.CategoricalGroup.Products

@[expose] public section

noncomputable section
namespace CatLib.CategoricalGroup
open CategoryTheory MonoidalCategory

universe v u w b c

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {A : Type w} [CommGroup A]
variable {S : Products.{v,u,w,b,c} C A}
  {D : Pentagon S}
  {ι κ : Type} [LinearOrder ι] [LinearOrder κ]

open Simplicial Opposite

namespace Pentagon

/-- A composite between objects equal to given ones. -/
def castComposite {M N P M' N' P' : C} (hM : M = M') (hN : N = N') (hP : P = P')
    (c : S.Pairing M N P) :
    S.Pairing M' N' P' :=
  hP ▸ hN ▸ hM ▸ c

theorem castComposite_heq {M N P M' N' P' : C} (hM : M = M') (hN : N = N') (hP : P = P')
    (c : S.Pairing M N P) :
    HEq (castComposite hM hN hP c) c := by
  subst hM hN hP
  rfl

/-- Changing the names of the six edges and the triangles transports the
corresponding associator. -/
theorem exists_cell_heq {A B E P Q X A' B' E' P' Q' X' : C}
    {cP : S.Pairing A B P} {cX : S.Pairing P E X}
    {cQ : S.Pairing B E Q} {cY : S.Pairing A Q X}
    {cP' : S.Pairing A' B' P'} {cX' : S.Pairing P' E' X'}
    {cQ' : S.Pairing B' E' Q'} {cY' : S.Pairing A' Q' X'}
    (h₁ : A = A') (h₂ : B = B') (h₃ : E = E') (h₁₂ : P = P')
    (h₂₃ : Q = Q') (hX : X = X') (hP : HEq cP cP') (hX' : HEq cX cX')
    (hQ : HEq cQ cQ') (hY : HEq cY cY') (a : S.Cell cP cX cQ cY) :
    ∃ a' : S.Cell cP' cX' cQ' cY', HEq a' a := by
  subst h₁ h₂ h₃ h₁₂ h₂₃ hX
  obtain rfl := eq_of_heq hP
  obtain rfl := eq_of_heq hX'
  obtain rfl := eq_of_heq hQ
  obtain rfl := eq_of_heq hY
  exact ⟨a, HEq.rfl⟩

end Pentagon
end CatLib.CategoricalGroup
