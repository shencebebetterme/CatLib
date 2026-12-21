/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 18:07:43 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Augmentation.Comparison

/-! # Bialgebras in the lax center

Write the axioms in the underlying category. Morphisms in the lax center
commute with the given crossing. In particular this condition applies
to all four structure maps of a bialgebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.Bimonad
open CategoryTheory MonoidalCategory Category Functor.OplaxMonoidal MonadAlgebras
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] {T : Monad C} [IsBimonad T]
open CentralHopf
open scoped MonObj ComonObj

structure LaxCentralCoalgebra (H : C) [ComonObj H] where
  s (X : C) : H ⊗ X ⟶ X ⊗ H
  natural {X Y : C} (f : X ⟶ Y) : H ◁ f ≫ s Y = s X ≫ f ▷ H
  unit : s (𝟙_ C) = (ρ_ H).hom ≫ (λ_ H).inv
  tensor (X Y : C) : s (X ⊗ Y) = (α_ H X Y).inv ≫ s X ▷ Y ≫ (α_ X H Y).hom ≫
    X ◁ s Y ≫ (α_ X Y H).inv
  counit (X : C) : s X ≫ X ◁ ε[H] = ε[H] ▷ X ≫ (λ_ X).hom ≫ (ρ_ X).inv
  comul (X : C) : s X ≫ X ◁ Δ[H] = Δ[H] ▷ X ≫ (α_ H H X).hom ≫ H ◁ s X ≫
    (α_ H X H).inv ≫ s X ▷ H ≫ (α_ X H H).hom

structure LaxCentralBialgebra (H : C) [MonObj H] [ComonObj H]
    extends LaxCentralCoalgebra H where
  one (X : C) : η[H] ▷ X ≫ s X = (λ_ X).hom ≫ (ρ_ X).inv ≫ X ◁ η[H]
  mul (X : C) : μ[H] ▷ X ≫ s X = (α_ H H X).hom ≫ H ◁ s X ≫ (α_ H X H).inv ≫
    s X ▷ H ≫ (α_ X H H).hom ≫ X ◁ μ[H]
  one_comul : η[H] ≫ Δ[H] = (λ_ (𝟙_ C)).inv ≫ (η[H] ⊗ₘ η[H])
  one_counit : η[H] ≫ ε[H] = 𝟙 _
  mul_comul : μ[H] ≫ Δ[H] = (Δ[H] ⊗ₘ Δ[H]) ≫ cross H (s H) H ≫ (μ[H] ⊗ₘ μ[H])
  mul_counit : μ[H] ≫ ε[H] = (ε[H] ⊗ₘ ε[H]) ≫ (λ_ (𝟙_ C)).hom

namespace Regular
variable (a : Regular T)

/-- Lemma 5.15. Neither fusion operator is assumed invertible. -/
def reconstruct :
    letI := a.mon
    letI := comon T
    LaxCentralBialgebra (T.obj (𝟙_ C)) := by
  let := a.mon
  let := comon T
  exact {
    s := a.s
    natural := a.natural
    unit := a.s_unit
    tensor := a.s_tensor
    counit := a.s_counit
    comul := a.s_diagonal
    one := a.s_one
    mul := a.m_cross
    one_comul := one_diagonal
    one_counit := IsBimonad.unit_one
    mul_comul := a.m_diagonal
    mul_counit := a.m_counit }

theorem invertible (h : RightPreHopf T) (X : C) : IsIso (a.s X) := by
  have := a.σ_iso h X
  exact T.forget.map_isIso (a.σ X)

end Regular
end CatLib.Bimonad
