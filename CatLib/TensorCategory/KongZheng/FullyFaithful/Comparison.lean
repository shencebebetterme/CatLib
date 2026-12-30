/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Comparison of two Deligne products of the same pair of categories.
-/
public import CatLib.CategoryTheory.Abelian.DeligneProduct.LinearLift
public import CatLib.TensorCategory.MatCompletion.Properties
public import CatLib.CategoryTheory.Abelian.DeligneProduct.ProductFunctor
public import CatLib.TensorCategory.KongZheng.RelativeUnique.Descent
public import CatLib.TensorCategory.WittRelation.ProductExtension

@[expose] public section
/-! # Comparison of Deligne products -/

universe w v v' u₁ u₂ u₃ u₄

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace CatLib.TensorCategory.IsDeligneProduct

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] {T : C × D ⥤ E}

section Equivalence

variable {E' : Type u₄} [Category.{v} E'] [Preadditive E'] [Linear k E'] {T' : C × D ⥤ E'}

/-- Two Deligne products of the same categories are equivalent by a functor carrying one
functor of two variables to the other. -/
theorem exists_functor_isEquivalence (h : IsDeligneProduct k T) (h' : IsDeligneProduct k T') :
    ∃ G : E ⥤ E', G.IsEquivalence ∧ G.Additive ∧ G.Linear k ∧ Nonempty (T ⋙ G ≅ T') := by
  have := h.hasFiniteBiproducts
  have := h'.hasFiniteBiproducts
  have := h.linearLift_full
  have := h.linearLift_faithful
  have := h'.linearLift_full
  have := h'.linearLift_faithful
  obtain ⟨e, _, _, ⟨i⟩⟩ := exists_equivalence_of_fullyFaithful (k := k)
    h.isBilinear.lift h'.isBilinear.lift h.exists_bicone_linearLift h'.exists_bicone_linearLift
  exact ⟨e.functor, inferInstance, inferInstance, inferInstance,
    ⟨Functor.isoWhiskerRight h.isBilinear.exteriorIso.symm _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (LinearTensorProduct.exterior k C D) i ≪≫
      h'.isBilinear.exteriorIso⟩⟩

end Equivalence

section Braided

variable [MonoidalCategory C] [BraidedCategory C] [MonoidalCategory D] [BraidedCategory D]
  [MonoidalCategory E] [MonoidalPreadditive E] [BraidedCategory E] [T.Monoidal]
  {E' : Type u₄} [Category.{v} E'] [Preadditive E'] [Linear k E'] [MonoidalCategory E']
  [MonoidalPreadditive E'] [BraidedCategory E'] {T' : C × D ⥤ E'} [T'.Monoidal]

/-- **Two braided Deligne products of the same braided categories are equivalent compatibly with
their functors.** -/
theorem exists_monoidal_equivalence (h : IsDeligneProduct k T) (hb : IsProdBraided T)
    (h' : IsDeligneProduct k T') (hb' : IsProdBraided T') :
    ∃ (G : E ⥤ E') (_ : G.Braided) (e : T ⋙ G ≅ T'),
      G.IsEquivalence ∧ G.Additive ∧ G.Linear k ∧ NatTrans.IsMonoidal e.hom := by
  obtain ⟨G, hG, hGa, hGl, ⟨e⟩⟩ := h.exists_functor_isEquivalence h'
  obtain ⟨hm, he⟩ := MonoidalDescent.exists_monoidal (U := T) (U' := T') e
    (fun H : E ⥤ E' => H.Additive) hGa
    (fun hH z => haveI := hH; inferInstance) (fun hH z => haveI := hH; inferInstance)
    (fun hH z => haveI := hH; inferInstance) (fun hH z => haveI := hH; inferInstance)
    (fun hH hH' α β hαβ => haveI := hH; haveI := hH'; h.app_ext _ _ hαβ)
    (fun {H H'} hH hH' θ hθ => by
      have := hH
      have := hH'
      exact ⟨extendIso H H' h θ fun f => hθ _ (MonoidalDescent.isRespected_map e f),
        fun a => extend_app_obj H H' _ h
          (fun f => hθ _ (MonoidalDescent.isRespected_map e f)) a⟩)
  refine ⟨G, { hm with braided := ?_ }, e, hG, hGa, hGl, he⟩
  let a : ∀ Z : E, G ⋙ tensorLeft (G.obj Z) ⟶ tensorRight Z ⋙ G := fun Z =>
    { app := fun W => μ G Z W ≫ G.map (β_ Z W).hom
      naturality := fun W W' g => by
        dsimp
        rw [μ_natural_right_assoc, ← G.map_comp, BraidedCategory.braiding_naturality_right,
          G.map_comp, Category.assoc] }
  let b : ∀ Z : E, G ⋙ tensorLeft (G.obj Z) ⟶ tensorRight Z ⋙ G := fun Z =>
    { app := fun W => (β_ (G.obj Z) (G.obj W)).hom ≫ μ G W Z
      naturality := fun W W' g => by
        dsimp
        rw [BraidedCategory.braiding_naturality_right_assoc, μ_natural_left, Category.assoc] }
  let a' : ∀ W : E, G ⋙ tensorRight (G.obj W) ⟶ tensorLeft W ⋙ G := fun W =>
    { app := fun Z => μ G Z W ≫ G.map (β_ Z W).hom
      naturality := fun Z Z' g => by
        dsimp
        rw [μ_natural_left_assoc, ← G.map_comp, BraidedCategory.braiding_naturality_left,
          G.map_comp, Category.assoc] }
  let b' : ∀ W : E, G ⋙ tensorRight (G.obj W) ⟶ tensorLeft W ⋙ G := fun W =>
    { app := fun Z => (β_ (G.obj Z) (G.obj W)).hom ≫ μ G W Z
      naturality := fun Z Z' g => by
        dsimp
        rw [BraidedCategory.braiding_naturality_left_assoc, μ_natural_right, Category.assoc] }
  suffices h0 : ∀ p q, (a (T.obj p)).app (T.obj q) = (b (T.obj p)).app (T.obj q) by
    intro Z W
    have h1 : ∀ q, (a' (T.obj q)).app Z = (b' (T.obj q)).app Z := fun q =>
      congrArg (fun t => t.app Z)
        (h.app_ext _ _ (θ := a' (T.obj q)) (θ' := b' (T.obj q)) fun p => h0 p q)
    exact congrArg (fun t => t.app W) (h.app_ext _ _ (θ := a Z) (θ' := b Z) h1)
  intro p q
  have hpq := NatTrans.IsMonoidal.tensor (τ := e.hom) p q
  have hqp := NatTrans.IsMonoidal.tensor (τ := e.hom) q p
  simp only [Functor.LaxMonoidal.comp_μ, Category.assoc] at hpq hqp
  change μ G (T.obj p) (T.obj q) ≫ G.map (β_ (T.obj p) (T.obj q)).hom =
    (β_ (G.obj (T.obj p)) (G.obj (T.obj q))).hom ≫ μ G (T.obj q) (T.obj p)
  have hT0 : μ T p q ≫ T.map (Prod.mkHom (β_ p.1 q.1).hom (β_ p.2 q.2).hom) =
      (β_ (T.obj p) (T.obj q)).hom ≫ μ T q p := hb p.1 q.1 p.2 q.2
  have hT0' : μ T' p q ≫ T'.map (Prod.mkHom (β_ p.1 q.1).hom (β_ p.2 q.2).hom) =
      (β_ (T'.obj p) (T'.obj q)).hom ≫ μ T' q p := hb' p.1 q.1 p.2 q.2
  rw [← cancel_mono (G.map (μ T q p) ≫ e.hom.app (q ⊗ p))]
  simp only [Category.assoc]
  rw [← G.map_comp_assoc, ← hT0, G.map_comp_assoc]
  have hn := e.hom.naturality
    (X := p ⊗ q) (Y := q ⊗ p) (Prod.mkHom (β_ p.1 q.1).hom (β_ p.2 q.2).hom)
  rw [Functor.comp_map] at hn
  erw [hn]
  rw [reassoc_of% hpq, hT0']
  erw [hqp]
  rw [← BraidedCategory.braiding_naturality_assoc]

end Braided

end CatLib.TensorCategory.IsDeligneProduct
