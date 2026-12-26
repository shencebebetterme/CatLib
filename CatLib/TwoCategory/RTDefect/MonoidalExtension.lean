/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Bilinear monoidal functors of pairs extend to a Deligne product.
-/
public import CatLib.TwoCategory.RTDefect.GeneratingFunctor
public import CatLib.TensorCategory.Deligne

@[expose] public section
/-! # Monoidal functors out of a Deligne product -/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorProduct CatLib.TensorCategory

universe w v u₁ u₂ u₃ u₄

namespace CatLib.TwoCategory.RTDefect

/-- A functor of pairs is bilinear: on the morphisms between two pairs it is a linear map of their
tensors. -/
def IsBilinear (k : Type w) [Field k]
    {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
    {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
    {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] (G : C × D ⥤ E) : Prop :=
  ∀ (X X' : C) (Y Y' : D), ∃ e : ((X ⟶ X') ⊗[k] (Y ⟶ Y')) →ₗ[k]
    (G.obj (X, Y) ⟶ G.obj (X', Y')), ∀ f g, e (f ⊗ₜ[k] g) = G.map (Prod.mkHom f g)

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
  {P : Type u₃} [Category.{v} P] [Preadditive P] [Linear k P]
  {E : Type u₄} [Category.{v} E] [Preadditive E] {T : C × D ⥤ P}

/-- A property of morphisms between pairs that is stable under sums holds if it holds for those
that come from morphisms of the two factors. -/
theorem pair_hom_induction (h : IsDeligneProduct k T) {x y : C × D}
    {motive : (T.obj x ⟶ T.obj y) → Prop} (zero : motive 0) (map : ∀ f, motive (T.map f))
    (add : ∀ φ ψ, motive φ → motive ψ → motive (φ + ψ)) (φ : T.obj x ⟶ T.obj y) : motive φ := by
  obtain ⟨e, he⟩ := h.exists_homEquiv x.1 y.1 x.2 y.2
  obtain ⟨t, rfl⟩ := e.surjective φ
  induction t using TensorProduct.inductionOn with
  | tmul f g => exact he f g ▸ map (Prod.mkHom f g)
  | add t t' ht ht' => exact (map_add e t t').symm ▸ add _ _ ht ht'

/-- The pairs generate a Deligne product. -/
theorem _root_.CatLib.TensorCategory.IsDeligneProduct.generates (h : IsDeligneProduct k T) : Generates k T where
  exists_biproduct Z := by
    obtain ⟨n, X, Y, b, hb⟩ := h.exists_biproduct Z
    exact ⟨n, fun i => (X i, Y i), b, hb⟩
  span_map _ _ := Submodule.eq_top_iff'.2 <| pair_hom_induction h (Submodule.zero_mem _)
    (fun f => Submodule.subset_span ⟨f, rfl⟩) fun _ _ => Submodule.add_mem _

/-- A bilinear functor of pairs is linear over that of a Deligne product. -/
theorem IsBilinear.isLinearOver [Linear k E] {G : C × D ⥤ E} (hG : IsBilinear k G)
    (h : IsDeligneProduct k T) : IsLinearOver k T G := fun x y => by
  obtain ⟨e, he⟩ := h.exists_homEquiv x.1 y.1 x.2 y.2
  obtain ⟨g, hg⟩ := hG x.1 y.1 x.2 y.2
  refine ⟨g ∘ₗ e.symm.toLinearMap, fun f => Eq.trans (congrArg g ?_) (hg f.1 f.2)⟩
  exact e.symm_apply_eq.2 (he f.1 f.2).symm

variable [MonoidalCategory E] [MonoidalPreadditive E]

variable [Linear k E] [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory P] [T.Monoidal]
  {G : C × D ⥤ E} [G.Monoidal]

/-- **The universal property of the Deligne product for monoidal functors**: a bilinear monoidal
functor of pairs extends to a linear monoidal functor. -/
theorem exists_monoidal_extension [MonoidalPreadditive P] [MonoidalLinear k P] [MonoidalLinear k E]
    [HasFiniteBiproducts E] (h : IsDeligneProduct k T) (hG : IsBilinear k G) :
    ∃ (F : P ⥤ E) (_ : F.Monoidal) (_ : F.Additive) (_ : F.Linear k) (e : T ⋙ F ≅ G),
      NatTrans.IsMonoidal e.hom :=
  have := h.hasFiniteBiproducts
  h.generates.exists_monoidal_extension (hG.isLinearOver h)

end CatLib.TwoCategory.RTDefect
