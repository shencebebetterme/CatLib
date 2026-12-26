/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Splittings of monads through adjunctions with split counits are Eilenberg–Moore objects.
-/
public import Canon.Lemmas.Bicategory.SimpleObjectFiniteness.AdjunctionAlgebra
public import Canon.Lemmas.CategoryTheory.Bicategory.PointFamily.SplitCounit
public import Canon.Lemmas.CategoryTheory.Bicategory.RelativeComposition

@[expose] public section
/-! # Eilenberg–Moore objects from split counits -/

universe w v u

open CategoryTheory Bicategory

noncomputable section

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {a b c : B} {q : a ⟶ a} [MonObj q]

namespace MonadSplitting

open SplitAlgebra

variable {l : a ⟶ b} {r : b ⟶ a}

variable (S : MonadSplitting q l r)

theorem rightAct_eq (f : c ⟶ b) : rightAct S.adj.counit f =
    (f ≫ r) ◁ S.ψ.hom ≫ (α_ f r q).hom ≫ f ◁ (rightModule S).actCod := by
  change _ = (f ≫ r) ◁ S.ψ.hom ≫ (α_ f r q).hom ≫ f ◁ (r ◁ S.ψ.inv ≫ (α_ r l r).inv ≫
    S.adj.counit ▷ r ≫ (λ_ r).hom)
  rw [rightAct, Bicategory.whiskerLeft_comp, ← associator_naturality_right_assoc,
    ← Bicategory.whiskerLeft_comp_assoc, Iso.hom_inv_id]
  bicategory

variable {s : 𝟙 b ⟶ r ≫ l} (hs : s ≫ S.adj.counit = 𝟙 _)

include hs

theorem full_compFunctor : ((rightModule S).compFunctor c).Full where
  map_surjective {f g} h := by
    let u : f ≫ r ⟶ g ≫ r := h.hom
    have hm : ((α_ f r q).hom ≫ f ◁ (rightModule S).actCod) ≫ u =
        u ▷ q ≫ (α_ g r q).hom ≫ g ◁ (rightModule S).actCod := h.comm
    obtain ⟨γ, hγ⟩ := exists_whiskerRight_eq_of_rightAct hs u (by
      rw [rightAct_eq, rightAct_eq, Category.assoc, hm, whisker_exchange_assoc])
    exact ⟨γ, MonadLMod.Hom.ext hγ⟩

end MonadSplitting

end CategoryTheory.Bicategory

end
