/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 02:27:57 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.ShiftDimension
public import CatLib.CategoryTheory.Homological.Relative.TensorExt

/-! # Relative Ext from two allowable projective presentations

FGS Proposition 3.4, including degree one. Tensor products are
left associated and the exponent is a natural number.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace AllowableExact
open Bar

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Preadditive D]
  {U : C ⥤ D} {L : D ⥤ C} [U.Additive] [U.Faithful]
  [U.PreservesMonomorphisms] [U.PreservesEpimorphisms]
  (a : L ⊣ U) (k : Type*) [CommRing k] [Linear k C]


open MonoidalCategory
variable [MonoidalCategory C] [MonoidalPreadditive C] [RigidCategory C] [MonoidalLinear k C]
  [MonoidalCategory D] [U.Monoidal] {K P V L₀ Q : C}
  {j : K ⟶ P} {π : P ⟶ 𝟙_ C} (h : AllowableExact U j π)
  (p : IsProjectiveRelativeTo U P)
  {i : L₀ ⟶ Q} {q : Q ⟶ V} (t : AllowableExact U i q) (s : IsProjectiveRelativeTo U Q)
  (W : C) (n : ℕ)

/-- Append `n` copies of `Kᘁ` to `W` on the right. -/
abbrev shifted (K W : C) (n : ℕ) : C :=
  (fun T => T ⊗ Kᘁ)^[n] W

/-- All higher extensions out of the unit reduce to degree one. -/
def unitShift :
    relativeExt a (𝟙_ C) k W (n+1) ≃ₗ[k] relativeExt a (𝟙_ C) k (shifted K W n) 1 := by
  induction n generalizing W with
  | zero => exact LinearEquiv.refl _ _
  | succ n ih =>
    exact (h.shiftEquiv a k W (n+1) p (Nat.succ_pos _)).trans
      ((fromUnit a k K W (n+1)).trans (ih (W ⊗ Kᘁ)))

/-- For degree at least two, first shift out of `V` and then out of the unit. -/
def tensorShift :
    relativeExt a V k W (n+2) ≃ₗ[k] relativeExt a (𝟙_ C) k (shifted K (W ⊗ L₀ᘁ) n) 1 :=
  (t.shiftEquiv a k W (n+1) s (Nat.succ_pos _)).trans
    ((fromUnit a k L₀ W (n+1)).trans (h.unitShift a k p (W ⊗ L₀ᘁ) n))

/-- The quotient description for degree one needs only the presentation of the unit. -/
def tensorQuotientFirst (V : C) :
    relativeExt a V k W 1 ≃ₗ[k]
      (K ⟶ W ⊗ Vᘁ) ⧸ LinearMap.range (Linear.leftComp k (W ⊗ Vᘁ) j) :=
  (fromUnit a k V W 1).trans (h.quotientEquiv a k (W ⊗ Vᘁ) p)

/-- The higher-degree formula with coefficient `W ⊗ L₀ᘁ ⊗ (Kᘁ)^n`. -/
def tensorQuotient :
    relativeExt a V k W (n+2) ≃ₗ[k]
      (K ⟶ shifted K (W ⊗ L₀ᘁ) n) ⧸
        LinearMap.range (Linear.leftComp k (shifted K (W ⊗ L₀ᘁ) n) j) :=
  (h.tensorShift a k p t s W n).trans (h.quotientEquiv a k _ p)

end AllowableExact

end CatLib
