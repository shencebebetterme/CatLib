/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TwoCategory.Condensation.Hom
public import CatLib.CategoryTheory.Biproducts.Retracts
public import CatLib.CategoryTheory.RetractImage
/-
The completion of a premultifusion 2-category with direct sums.
-/
public import CatLib.TwoCategory.Classification.Centre.Extended
public import CatLib.TwoCategory.Classification.Corners.Premultifusion
public import CatLib.TwoCategory.Classification.Gray.Completion.Monads

@[expose] public section
open CatLib
/-!
# Completions of linear Gray monoids with direct sums

Let a premultifusion 2-category `D` be embedded in a linear Gray monoid `D'` with direct sums of
1-morphisms and of the objects of `D`, which it generates additively.  Then the completion of `D'`
is multifusion and weakly equivalent to `D`.

* `CatLib.HigherCategory.MultifusionClassification.IsAdditivelyDense.isWeakEquivalence_comp`: additively
  dense functors followed by dense embeddings are weak equivalences.
* `CatLib.HigherCategory.MultifusionClassification.IsPremultifusion.isMultifusion_completion`: the
  completion is multifusion.
-/

universe w u v₁ v₂ u₁ u₂

open CategoryTheory Bicategory CatLib.TwoCategory CatLib.TensorCategory Limits
open CatLib.HigherCategory.GrayCategories

namespace CatLib.HigherCategory.MultifusionClassification

variable {k : Type w} [Field k] {ι : Type} {D D' : LinearGrayCat.{w, u} k ι}

/-- The target of a dense embedding has direct sums of 1-morphisms if its source has them and its
idempotents split. -/
theorem IsDenseEmbedding.hasFiniteBiproducts {Φ : LinearGrayCat.Functor D D'}
    (hΦ : IsDenseEmbedding Φ) {i j : ι} (h : ∀ x y : D.hom i j, HasFiniteBiproducts (x ⟶ y))
    (y y' : D'.hom i j) [IsIdempotentComplete (y ⟶ y')] : HasFiniteBiproducts (y ⟶ y') := by
  obtain ⟨x, ⟨c⟩⟩ := hΦ.exists_retract_id y
  obtain ⟨x', ⟨d⟩⟩ := hΦ.exists_retract_id y'
  have := h x x'
  have := ((Φ.fn i j).linear x x').1
  let G := postcomp _ d.f ⋙ precomp y' c.g
  refine hasFiniteBiproducts_of_retracts ((Φ.fn i j).map x x' ⋙ G) fun f => ?_
  obtain ⟨g, ⟨t⟩⟩ := hΦ.exists_retract ((c.f ≫ f) ≫ d.g)
  exact ⟨g, ⟨((c.homRetract d).map ((evaluation _ _).obj f)).trans (t.map G)⟩⟩

/-- **An additively dense functor followed by a dense embedding is a weak equivalence** if it is
bijective on 2-morphisms and its source has direct sums of 1-morphisms and split idempotents. -/
theorem IsAdditivelyDense.isWeakEquivalence_comp {Φ : LinearGrayCat.Functor D D'}
    (hΦ : IsAdditivelyDense Φ) (hf : ∀ {i j : ι} (x y : D.hom i j), ((Φ.fn i j).map x y).Full)
    (hf' : ∀ {i j : ι} (x y : D.hom i j), ((Φ.fn i j).map x y).Faithful)
    (h : ∀ {i j : ι} (x y : D.hom i j), HasFiniteBiproducts (x ⟶ y))
    (h' : ∀ {i j : ι} (x y : D.hom i j), IsIdempotentComplete (x ⟶ y))
    {D'' : LinearGrayCat.{w, u} k ι} {Ψ : LinearGrayCat.Functor D' D''} (hΨ : IsDenseEmbedding Ψ) :
    (Φ.comp Ψ).IsWeakEquivalence where
  isEquivalence i j x y := by
    have := hf x y
    have := hf' x y
    have := hΨ.full (Φ.obj i j x) (Φ.obj i j y)
    have := hΨ.faithful (Φ.obj i j x) (Φ.obj i j y)
    have := h x y
    have := h' x y
    have := ((Φ.fn i j).linear x y).1
    let F := (Φ.fn i j).map x y ⋙ (Ψ.fn i j).map _ _
    have : F.EssSurj := ⟨fun c => by
      obtain ⟨g, ⟨r⟩⟩ := hΨ.exists_retract c
      obtain ⟨n, f, s, p, hs⟩ := hΦ.exists_sum g
      obtain ⟨a, ⟨r'⟩⟩ := exists_retract_of_sum ((Φ.fn i j).map x y) hs
      exact CatLib.mem_essImage_of_retract (.ofFullyFaithful F) (r.trans (r'.map ((Ψ.fn i j).map _ _)))⟩
    exact { : F.IsEquivalence }
  generates i j := (hΨ.generates i j).trans fun z => (hΦ.generates i j z).map (Ψ.fn i j)

/-- **The completion of a linear Gray monoid with direct sums that a premultifusion 2-category
generates additively is multifusion.** -/
theorem IsPremultifusion.isMultifusion_completion {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] {D D' : LinearGrayCat.{u, u} k (Fin 1)} (hD : IsPremultifusion D)
    {Φ : LinearGrayCat.Functor D D'} (hΦ : IsAdditivelyDense Φ)
    (hf : ∀ {i j : Fin 1} (x y : D.hom i j), ((Φ.fn i j).map x y).Full)
    (hf' : ∀ {i j : Fin 1} (x y : D.hom i j), ((Φ.fn i j).map x y).Faithful)
    (h₁ : ∀ y y' : D'.hom 0 0, HasFiniteBiproducts (y ⟶ y'))
    (h₂ : ∀ {n : ℕ} (x : Fin n → D.hom 0 0),
      ∃ P : D'.hom 0 0,
        Nonempty (CatLib.TwoCategory.DirectSum (fun s => (Φ.obj 0 0 (x s) : D'.hom 0 0)) P)) :
    (Φ.comp (completionInclusion.app D')).IsWeakEquivalence ∧
      (completion.obj D').IsMultifusion := by
  have hΨ := isDenseEmbedding_completionInclusion D'
  have h₀ {i j : Fin 1} (x y : D.hom i j) : Linear.IsFiniteSemisimple k (x ⟶ y) := by
    obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim j 0
    exact hD.isFiniteSemisimple x y
  have hE := hΦ.isWeakEquivalence_comp hf hf' (fun x y => (h₀ x y).1.toHasFiniteBiproducts)
    (fun x y => (h₀ x y).1.toIsIdempotentComplete) hΨ
  have hbi (y y' : (completion.obj D').hom 0 0) : HasFiniteBiproducts (y ⟶ y') :=
    have := isIdempotentComplete_completion D' y y'
    hΨ.hasFiniteBiproducts h₁ y y'
  refine ⟨hE, hD.isMultifusion hE hbi (isIdempotentComplete_completion D') fun x => ?_⟩
  obtain ⟨P, ⟨S⟩⟩ := h₂ x
  exact ⟨_, ⟨S.map (((completionInclusion.app D').fn 0 0).toPseudofunctor) fun a b =>
    (((completionInclusion.app D').fn 0 0).linear a b).1⟩,
    fun p M hp => exists_monadSplitting_completion D' P p (M := M) hp⟩

end CatLib.HigherCategory.MultifusionClassification
