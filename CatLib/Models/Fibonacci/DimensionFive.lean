/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 11:19:23 +08:00
-/
module

public import CatLib.Models.Fibonacci.OtherRoot
public import CatLib.FusionCategory.Witt.Product
public import CatLib.FusionCategory.Witt.ProductPositivity
public import CatLib.FusionCategory.OddSquarefree.Classification

/-! # A nondegenerate braided fusion category of categorical dimension five

The product of Fibonacci and its other Galois conjugate has global dimension
five but nonintegral Frobenius–Perron dimension.
-/

@[expose] public section
noncomputable section
namespace CatLib.OddSquarefree
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
open FiniteGroupRepresentations

private theorem product_example (X : Witt.Model ℂ) (pu : IsPseudoUnitary X.C)
    (poly : let D := fusionGlobalFPDim (C := X.C) ℂ
            D ^ 2 - 5 * D + 5 = 0) :
    ∃ Z : Witt.Model ℂ,
      (∀ w, categoricalDimOfIso (D := Z.C) ℂ w = 5) ∧
      ∀ n : ℕ, fusionGlobalFPDim (C := Z.C) ℂ ≠ n := by
  let d := fusionGlobalFPDim (C := X.C) ℂ
  have int : IsIntegral ℤ (d : ℂ) :=
    (fusionGlobalFPDim_isIntegral (C := X.C) ℂ).map Complex.ofRealHom.toIntAlgHom
  have eq : (d : ℂ) ^ 2 - 5 * d + 5 = 0 := by exact_mod_cast poly
  obtain ⟨σ,_,mul,irr⟩ := Fibonacci.conjugate_root d int eq
  let Y := X.conjugate σ.toRingEquiv
  let p := X.tensorProduct Y
  obtain ⟨s,hs⟩ := pu
  have hY : categoricalDimOfIso (D := Y.C) ℂ s =
      σ (categoricalDimOfIso (D := X.C) ℂ s) := conjugate_categoricalDim (C := X.C) σ.toRingEquiv s
  have hF : fusionGlobalFPDim (C := Y.C) ℂ = d := conjugate_globalFPDim (C := X.C) σ.toRingEquiv
  refine ⟨X.tensor Y,fun w => ?_,fun n hn => irr n ?_⟩
  · rw [p.categoricalDimOfIso_mul s s w,hY,hs]
    exact mul
  · rw [← p.globalFPDim,hF] at hn
    rw [sq]
    exact_mod_cast hn

/-- Categorical dimension cannot replace FP dimension in the odd square-free
classification. The example is even nondegenerate. -/
theorem dimension_five :
    ∃ Z : Witt.Model ℂ,
      (∀ w, categoricalDimOfIso (D := Z.C) ℂ w = 5) ∧
      (∀ n : ℕ, fusionGlobalFPDim (C := Z.C) ℂ ≠ n) ∧
      ∀ (G : Type) [Group G] [Fintype G] (e : Z.C ≌ FDRep ℂ G),
        e.functor.Linear ℂ → e.functor.Additive → ¬ Nonempty e.functor.Monoidal := by
  let X := Witt.ofCategory ℂ Fibonacci.Category
    (Fibonacci.ribbon.isModular_iff_isMugerNondegenerate.mp Fibonacci.modular)
  obtain ⟨Z,h,f⟩ := product_example X Fibonacci.pseudoUnitary Fibonacci.global_polynomial
  refine ⟨Z,h,f,?_⟩
  intro G g fg e l a m
  obtain ⟨m⟩ := m
  let : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  let := symmetricFusionStructure ℂ G
  apply f (Nat.card G)
  rw [fusionGlobalFPDim_equivalence ℂ e,FiniteGroupRepresentations.globalFPDim]

end CatLib.OddSquarefree
