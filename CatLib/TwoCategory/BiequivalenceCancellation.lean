/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.CategoryTheory.Bicategory.PointwiseEquivalence
public import CatLib.TwoCategory.CompositionComparison
public import CatLib.TwoCategory.EquivalenceReflection

/-! # Cancellation and two out of six for biequivalences

A pseudofunctor that induces equivalences on the hom categories between
a family of representatives does so on all hom categories. Applying this
test to the images of a biequivalence gives cancellation on the source.
For cancellation on the target it suffices to lift equivalences of objects.
-/

@[expose] public section
open CategoryTheory Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans
set_option backward.isDefEq.respectTransparency false

namespace CategoryTheory.Functor

/-- The middle functor of three is an equivalence if the composites of neighbours are. -/
theorem isEquivalence_middle {A B C D : Type*} [Category* A] [Category* B] [Category* C]
    [Category* D] (F : A ⥤ B) (G : B ⥤ C) (H : C ⥤ D) [(F ⋙ G).IsEquivalence]
    [(G ⋙ H).IsEquivalence] : G.IsEquivalence := by
  let M := H ⋙ (G ⋙ H).inv
  let N := (F ⋙ G).inv ⋙ F
  have i : G ⋙ M ≅ 𝟭 B := (G ⋙ H).asEquivalence.unitIso.symm
  have j : N ⋙ G ≅ 𝟭 C := (F ⋙ G).asEquivalence.counitIso
  have e : N ≅ M := (Functor.rightUnitor N).symm ≪≫ Functor.isoWhiskerLeft N i.symm ≪≫
    (Functor.associator N G M).symm ≪≫ Functor.isoWhiskerRight j M ≪≫ Functor.leftUnitor M
  exact (CategoryTheory.Equivalence.mk G M i.symm
    (Functor.isoWhiskerRight e.symm G ≪≫ j)).isEquivalence_functor

/-- Two adjacent composite equivalences already determine the first factor. -/
theorem isEquivalence_first {A B C D : Type*} [Category* A] [Category* B] [Category* C]
    [Category* D] (F : A ⥤ B) (G : B ⥤ C) (H : C ⥤ D) [(F ⋙ G).IsEquivalence]
    [(G ⋙ H).IsEquivalence] : F.IsEquivalence := by
  have := isEquivalence_middle F G H
  exact isEquivalence_of_comp_right F G

end CategoryTheory.Functor

namespace CatLib.TwoCategory

variable {A B C D : Type*} [Bicategory A] [Bicategory B] [Bicategory C] [Bicategory D]
  {F : A ⥤ᵖ B} {G : B ⥤ᵖ C} {H : C ⥤ᵖ D}

/-- To test local equivalence, one representative per equivalence class suffices. -/
theorem local_equivalence_of_representatives (G : B ⥤ᵖ C) {ι : Type*} (r : ι → B)
    (cover : ∀ b, ∃ i, Nonempty (Bicategory.Equivalence (r i) b))
    (h : ∀ i j, (G.mapFunctor (r i) (r j)).IsEquivalence) (x y : B) :
    (G.mapFunctor x y).IsEquivalence := by
  obtain ⟨i, ⟨a⟩⟩ := cover x
  obtain ⟨j, ⟨b⟩⟩ := cover y
  have h₁ : (G.mapFunctor (r i) y).IsEquivalence := by
    have := h i j
    have := b.isEquivalence.postcomp (r i)
    have := (maps_equivalence G b.isEquivalence).postcomp (G.obj (r i))
    have := Functor.isEquivalence_of_iso (mapPostcomp G (r i) b.hom).symm
    exact Functor.isEquivalence_of_comp_left (postcomp _ b.hom) _
  have := a.isEquivalence.precomp y
  have := (maps_equivalence G a.isEquivalence).precomp (G.obj y)
  have := Functor.isEquivalence_of_iso (mapPrecomp G a.hom y)
  exact Functor.isEquivalence_of_comp_right _ (precomp _ (G.map a.hom))

namespace IsBiequivalence

/-- One may test essential surjectivity by equivalence 1-cells. -/
theorem criterion (F : A ⥤ᵖ B) : IsBiequivalence F ↔
    (∀ a b, (F.mapFunctor a b).IsEquivalence) ∧
      ∀ b, ∃ (a : A) (e : F.obj a ⟶ b), Bicategory.IsEquivalence e := by
  refine ⟨fun h => ⟨h.onHom, fun b => ?_⟩, fun h => ⟨h.1, fun b => ?_⟩⟩
  · obtain ⟨a, ⟨e⟩⟩ := h.onObjects b
    exact ⟨a, e.hom, e.isEquivalence⟩
  · obtain ⟨a, f, hf⟩ := h.2 b
    obtain ⟨e, -⟩ := (isEquivalence_iff_exists_equivalence _).mp hf
    exact ⟨a, ⟨e⟩⟩

/-- Equivalences on objects and comparison squares on hom categories suffice.
No coherence in triples of objects is required. -/
theorem iff_of_comparisons {Q : A ⥤ᵖ B} (e : ∀ a, F.obj a ⟶ Q.obj a)
    (he : ∀ a, Bicategory.IsEquivalence (e a))
    (n : ∀ a b, F.mapFunctor a b ⋙ postcomp _ (e b) ≅ Q.mapFunctor a b ⋙ precomp _ (e a)) :
    IsBiequivalence F ↔ IsBiequivalence Q := by
  rw [criterion F, criterion Q]
  refine and_congr (forall₂_congr fun a b => ?_) (forall_congr' fun b => exists_congr fun a => ?_)
  · have h₁ := Bicategory.IsEquivalence.postcomp (he b) (F.obj a)
    have h₂ := Bicategory.IsEquivalence.precomp (he a) (Q.obj b)
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := CategoryTheory.Functor.isEquivalence_of_iso (n a b)
      exact CategoryTheory.Functor.isEquivalence_of_comp_right _ (precomp (Q.obj b) (e a))
    · have := CategoryTheory.Functor.isEquivalence_of_iso (n a b).symm
      exact CategoryTheory.Functor.isEquivalence_of_comp_right _ (postcomp (F.obj a) (e b))
  · obtain ⟨e', he', -⟩ := (he a).exists_inverse
    exact ⟨fun ⟨f, hf⟩ => ⟨e' ≫ f, he'.comp hf⟩, fun ⟨f, hf⟩ => ⟨e a ≫ f, (he a).comp hf⟩⟩

/-- Biequivalence is invariant under pseudonatural equivalence. -/
theorem iff_of_equivalence {Q : A ⥤ᵖ B} (e : Bicategory.Equivalence F Q) :
    IsBiequivalence F ↔ IsBiequivalence Q :=
  iff_of_comparisons e.hom.app (fun a => (e.appEquivalence a).isEquivalence)
    (fun _ _ => NatIso.ofComponents e.hom.naturality (fun f => e.hom.naturality_naturality f))

/-- Cancel a local equivalence on the target. -/
theorem of_comp_local (h : IsBiequivalence (F.comp G))
    (hg : ∀ i j, (G.mapFunctor i j).IsEquivalence) : IsBiequivalence F where
  onHom a b := by
    have := hg (F.obj a) (F.obj b)
    have : (F.mapFunctor a b ⋙ G.mapFunctor (F.obj a) (F.obj b)).IsEquivalence := h.onHom a b
    exact Functor.isEquivalence_of_comp_right _ (G.mapFunctor (F.obj a) (F.obj b))
  onObjects b := by
    obtain ⟨a, ⟨e⟩⟩ := h.onObjects (G.obj b)
    exact ⟨a, nonempty_equivalence_of_map G hg (a := F.obj a) (b := b) e⟩

theorem of_comp_right (h : IsBiequivalence (F.comp G)) (hg : IsBiequivalence G) :
    IsBiequivalence F :=
  h.of_comp_local hg.onHom

/-- Cancel a biequivalence on the source. -/
theorem of_comp_left (hf : IsBiequivalence F) (h : IsBiequivalence (F.comp G)) :
    IsBiequivalence G where
  onHom := local_equivalence_of_representatives G F.obj hf.onObjects fun a b => by
    have := hf.onHom a b
    have : (F.mapFunctor a b ⋙ G.mapFunctor (F.obj a) (F.obj b)).IsEquivalence := h.onHom a b
    exact Functor.isEquivalence_of_comp_left (F.mapFunctor a b) _
  onObjects c := by
    obtain ⟨a, e⟩ := h.onObjects c
    exact ⟨F.obj a, e⟩

/-- If both adjacent composites are biequivalences, the first leg is one. -/
theorem first (h : IsBiequivalence (F.comp G)) (k : IsBiequivalence (G.comp H)) :
    IsBiequivalence F where
  onHom a b := by
    have : (F.mapFunctor a b ⋙ G.mapFunctor (F.obj a) (F.obj b)).IsEquivalence := h.onHom a b
    have : (G.mapFunctor (F.obj a) (F.obj b) ⋙ H.mapFunctor _ _).IsEquivalence :=
      k.onHom (F.obj a) (F.obj b)
    exact Functor.isEquivalence_first (F.mapFunctor a b)
      (G.mapFunctor (F.obj a) (F.obj b)) (H.mapFunctor _ _)
  onObjects b := by
    obtain ⟨a, ⟨e⟩⟩ := h.onObjects (G.obj b)
    exact ⟨a, nonempty_equivalence_of_map (G.comp H) k.onHom
      (a := F.obj a) (b := b) (mapEquivalence H e)⟩

/-- Biequivalences of arbitrary bicategories satisfy two out of six. -/
theorem two_of_six (h : IsBiequivalence (F.comp G)) (k : IsBiequivalence (G.comp H)) :
    IsBiequivalence F ∧ IsBiequivalence G ∧ IsBiequivalence H ∧
      IsBiequivalence ((F.comp G).comp H) := by
  have hf := h.first k
  have hg := hf.of_comp_left h
  have hh := hg.of_comp_left k
  exact ⟨hf, hg, hh, h.comp hh⟩

end IsBiequivalence
end CatLib.TwoCategory
