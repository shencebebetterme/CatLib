/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:59:17 +08:00
-/
module

public import CatLib.FusionCategory.Witt.Presentation

/-! # Simple objects for complementary braided embeddings

For a product witness the pairs of simple classes parametrize the target simples
via `(i,j) ↦ F(i) ⊗ G(j)`. This is independent of any particular matrix model.
-/

@[expose] public section
noncomputable section
namespace CatLib.Witt.Product
open CategoryTheory MonoidalCategory Limits FusionImage
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X Y Z : Model k}
    (p : Product X Y Z)

/-- The bijection on simples, together with actual isomorphisms for the chosen representatives. -/
def simplePairs :
    Σ e : SimpleClass X.C × SimpleClass Y.C ≃ SimpleClass Z.C,
      ∀ i j, (e (i,j)).rep ≅ p.F.obj i.rep ⊗ p.G.obj j.rep :=
  FusionImage.pairLabels k p.F p.G p.ff p.gg p.centralizer X.nd

/-- Reindex a sum over the target simples by pairs in the two factors. -/
theorem sum_simples [Fintype (SimpleClass X.C)] [Fintype (SimpleClass Y.C)]
    [Fintype (SimpleClass Z.C)] {M : Type*} [AddCommMonoid M]
    (f : SimpleClass Z.C → M) (g : SimpleClass X.C → SimpleClass Y.C → M)
    (h : ∀ (i : SimpleClass X.C) (j : SimpleClass Y.C) (l : SimpleClass Z.C),
      (l.rep ≅ p.F.obj i.rep ⊗ p.G.obj j.rep) → f l = g i j) :
    ∑ l, f l = ∑ i, ∑ j, g i j := by
  obtain ⟨e,iso⟩ := p.simplePairs
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h i j _ (iso i j)

end CatLib.Witt.Product
