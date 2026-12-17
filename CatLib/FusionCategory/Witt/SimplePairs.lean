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
      ∀ i j, (e (i,j)).rep ≅ p.F.obj i.rep ⊗ p.G.obj j.rep := by
  letI := FiniteAbelianCategory.finite_simples (k := k) (C := Z.C)
  letI := Fintype.ofFinite (SimpleClass Z.C)
  let S := classes k p.F p.ff
  have h : S.centralizer = classes k p.G p.gg := centralizer_eq k p.F p.ff p.G p.gg p.centralizer
  let e := equivalenceToFullImage p.F p.ff S.property (property k p.F p.ff)
  let f := equivalenceToFullImage p.G p.gg S.centralizer.property (by
    intro W
    rw [h]
    exact property k p.G p.gg W)
  let a := SimpleClass.equivOfEquivalence e
  let b := SimpleClass.equivOfEquivalence f
  have nd := nondegenerate_image k p.F p.ff X.nd
  refine ⟨(a.prodCongr b).trans (S.multiplicationEquiv nd), fun i j => ?_⟩
  let v := S.property.ι.mapIso (SimpleClass.mapRepIso e.functor i)
  let w := S.centralizer.property.ι.mapIso (SimpleClass.mapRepIso f.functor j)
  exact S.multiplicationRepIso nd (a i) (b j) ≪≫ asIso (v.hom ⊗ₘ w.hom)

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
