/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lemmas/Semisimple/FullImage.
-/
module

public import CatLib.TensorCategory.EndRing
public import CatLib.CategoryTheory.Semisimple.FullImage
public import CatLib.CategoryTheory.Semisimple.SchurFamily.Properties

@[expose] public section

namespace CategoryTheory.Semisimple

open Limits

universe v u w

variable {k : Type*} [Field k] {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]
variable {I : Type w} {S : I → D}
/-- A finite sum of members of a Schur family has semisimple endomorphism ring. -/
theorem Decomposition.isSemisimpleRing_end {Z : D} (E : Decomposition S Z)
    (o : HomOrthogonal S) (hs : ∀ i (f : S i ⟶ S i), ∃ c : k, f = c • 𝟙 (S i))
    (h0 : ∀ i, 𝟙 (S i) ≠ 0) : IsSemisimpleRing (End Z) := by
  have hi : ∀ i j (f : S i ⟶ S j), f ≠ 0 → IsIso f := by
    intro i j f hf
    by_cases h : i = j
    · subst j
      obtain ⟨c, rfl⟩ := hs i f
      have hc : c ≠ 0 := fun he => hf (by rw [he, zero_smul])
      exact ⟨⟨c⁻¹ • 𝟙 _, by simp [smul_smul, hc],
        by simp [smul_smul, hc]⟩⟩
    exact (hf (o.eq_zero h f)).elim
  obtain ⟨b, hb, ⟨hbil⟩⟩ := E.exists_bicone
  rw [← hb]
  exact CatLib.TensorCategory.isSemisimpleRing_end_of_bicone_of_isIso b hbil
    (fun i => h0 (E.idx i)) (fun i j => hi (E.idx i) (E.idx j))

section Full

variable {C : Type*} [Category C] (G : C ⥤ D)
variable (c : I → C) (e : ∀ i, c i ⟶ c i) (ι : ∀ i, S i ⟶ G.obj (c i))
  (ρ : ∀ i, G.obj (c i) ⟶ S i)

include G in
/-- Let `G` be a full functor and let the objects `S i` be retracts of the objects `G (c i)`
whose idempotents are the images of endomorphisms `e i` of `c i`. If `G` kills
`e i ≫ x ≫ e j` for all `i ≠ j` and all `x`, then the family `S` is Hom-orthogonal. -/
theorem homOrthogonal_of_full [G.Full] (hιρ : ∀ i, ι i ≫ ρ i = 𝟙 (S i))
    (hρι : ∀ i, ρ i ≫ ι i = G.map (e i))
    (horth : ∀ i j, i ≠ j → ∀ x : c i ⟶ c j, G.map (e i ≫ x ≫ e j) = 0) : HomOrthogonal S := by
  intro i j hij
  refine ⟨fun f g => ?_⟩
  have key : ∀ f : S i ⟶ S j, f = 0 := by
    intro f
    obtain ⟨x, hx⟩ := G.map_surjective (ρ i ≫ f ≫ ι j)
    have h1 : ρ i ≫ f ≫ ι j = 0 := by
      calc ρ i ≫ f ≫ ι j = (ρ i ≫ ι i) ≫ (ρ i ≫ f ≫ ι j) ≫ (ρ j ≫ ι j) := by
            simp only [Category.assoc, reassoc_of% hιρ]
        _ = G.map (e i ≫ x ≫ e j) := by
            rw [hρι, hρι, ← hx, G.map_comp, G.map_comp]
        _ = 0 := horth i j hij x
    calc f = ι i ≫ (ρ i ≫ f ≫ ι j) ≫ ρ j := by
          simp only [Category.assoc, reassoc_of% hιρ, hιρ, Category.comp_id]
      _ = 0 := by rw [h1, zero_comp, comp_zero]
  rw [key f, key g]

include G in
/-- Let `G` be a full functor and let the objects `S i` be retracts of the objects `G (c i)`
whose idempotents are the images of endomorphisms `e i` of `c i`. If the image of
`e i ≫ x ≫ e i` is a multiple of the image of `e i` for all `x`, then the endomorphisms of `S i`
are scalars. -/
theorem exists_eq_smul_id_of_full [G.Full] (hιρ : ∀ i, ι i ≫ ρ i = 𝟙 (S i))
    (hρι : ∀ i, ρ i ≫ ι i = G.map (e i))
    (hscal : ∀ i (x : c i ⟶ c i), ∃ a : k, G.map (e i ≫ x ≫ e i) = a • G.map (e i)) (i : I)
    (f : S i ⟶ S i) : ∃ a : k, f = a • 𝟙 (S i) := by
  obtain ⟨x, hx⟩ := G.map_surjective (ρ i ≫ f ≫ ι i)
  obtain ⟨a, ha⟩ := hscal i x
  refine ⟨a, ?_⟩
  have h1 : ρ i ≫ f ≫ ι i = a • G.map (e i) := by
    calc ρ i ≫ f ≫ ι i = (ρ i ≫ ι i) ≫ (ρ i ≫ f ≫ ι i) ≫ (ρ i ≫ ι i) := by
          simp only [Category.assoc, reassoc_of% hιρ]
      _ = G.map (e i ≫ x ≫ e i) := by
          rw [hρι, ← hx, G.map_comp, G.map_comp]
      _ = a • G.map (e i) := ha
  calc f = ι i ≫ (ρ i ≫ f ≫ ι i) ≫ ρ i := by
        simp only [Category.assoc, reassoc_of% hιρ, hιρ, Category.comp_id]
    _ = a • 𝟙 (S i) := by
        rw [h1, ← hρι, Linear.smul_comp, Linear.comp_smul, Category.assoc, hιρ,
          Category.comp_id, hιρ]

include G in
/-- A retract of `G (c i)` whose idempotent is the image of `e i` is not zero when the image of
`e i` is not zero. -/
theorem id_ne_zero_of_full (hρι : ∀ i, ρ i ≫ ι i = G.map (e i))
    (hne : ∀ i, G.map (e i) ≠ 0) (i : I) : 𝟙 (S i) ≠ 0 := by
  intro h
  apply hne i
  rw [← hρι, ← Category.id_comp (ι i), h, zero_comp, comp_zero]

include G in
/-- If the image under `G` of the identity of `Z` is a finite sum of images of morphisms
`u t ≫ e (j t) ≫ v t`, where the objects `S i` are retracts of the objects `G (c i)` with
idempotents the images of the `e i` and form a Hom-orthogonal family with scalar endomorphisms,
then `G Z` is a finite direct sum of members of the family. -/
theorem Decomposition.nonempty_of_full (o : HomOrthogonal S)
    (hs : ∀ i (f : S i ⟶ S i), ∃ a : k, f = a • 𝟙 (S i))
    (hρι : ∀ i, ρ i ≫ ι i = G.map (e i)) {Z : C} {T : Type*} [Fintype T] (j : T → I)
    (u : ∀ t, Z ⟶ c (j t)) (v : ∀ t, c (j t) ⟶ Z)
    (h : G.map (𝟙 Z) = ∑ t, G.map (u t ≫ e (j t) ≫ v t)) :
    Nonempty (Decomposition S (G.obj Z)) := by
  refine Decomposition.nonempty_of_sum_comp_eq_id o hs j (fun t => G.map (u t) ≫ ρ (j t))
    (fun t => ι (j t) ≫ G.map (v t)) ?_
  rw [← G.map_id, h]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Category.assoc, ← Category.assoc (ρ (j t)), hρι, G.map_comp, G.map_comp]

include G in
/-- **Semisimplicity of the image of a full functor.** Let `G : C ⥤ D` be a full functor to a
category that is linear over a field, such that every object of `D` is a retract of an object
`G Z`. Let the objects `S i` of `D` be retracts of objects `G (c i)` whose idempotents are the
images of endomorphisms `e i` of `c i`, and suppose that `G` kills `e i ≫ x ≫ e j` for `i ≠ j`,
that the image of `e i ≫ x ≫ e i` is a multiple of the image of `e i`, that the image of `e i` is
not zero, and that the image of every identity is a finite sum of images of morphisms
`u ≫ e i ≫ v`. Then every object of `D` is a finite direct sum of members of the family `S`, which
is Hom-orthogonal with scalar endomorphisms and nonzero members. -/
theorem schur_of_full [G.Full] (hιρ : ∀ i, ι i ≫ ρ i = 𝟙 (S i))
    (hρι : ∀ i, ρ i ≫ ι i = G.map (e i))
    (horth : ∀ i j, i ≠ j → ∀ x : c i ⟶ c j, G.map (e i ≫ x ≫ e j) = 0)
    (hscal : ∀ i (x : c i ⟶ c i), ∃ a : k, G.map (e i ≫ x ≫ e i) = a • G.map (e i))
    (hne : ∀ i, G.map (e i) ≠ 0)
    (hres : ∀ Z : C, ∃ (T : Type) (_ : Fintype T) (j : T → I) (u : ∀ t, Z ⟶ c (j t))
      (v : ∀ t, c (j t) ⟶ Z), G.map (𝟙 Z) = ∑ t, G.map (u t ≫ e (j t) ≫ v t))
    (hret : ∀ Y : D, ∃ (Z : C) (i : Y ⟶ G.obj Z) (r : G.obj Z ⟶ Y), i ≫ r = 𝟙 Y) :
    HomOrthogonal S ∧ (∀ i (f : S i ⟶ S i), ∃ a : k, f = a • 𝟙 (S i)) ∧ (∀ i, 𝟙 (S i) ≠ 0) ∧
      (∀ Z : C, Nonempty (Decomposition S (G.obj Z))) ∧
      ∀ Y : D, Nonempty (Decomposition S Y) := by
  have o : HomOrthogonal S := homOrthogonal_of_full G c e ι ρ hιρ hρι horth
  have hs : ∀ i (f : S i ⟶ S i), ∃ a : k, f = a • 𝟙 (S i) :=
    exists_eq_smul_id_of_full G c e ι ρ hιρ hρι hscal
  have hZ : ∀ Z : C, Nonempty (Decomposition S (G.obj Z)) := fun Z => by
    obtain ⟨T, hT, j, u, v, h⟩ := hres Z
    exact Decomposition.nonempty_of_full G c e ι ρ o hs hρι j u v h
  refine ⟨o, hs, id_ne_zero_of_full G c e ι ρ hρι hne, hZ, fun Y => ?_⟩
  obtain ⟨Z, i, r, hir⟩ := hret Y
  obtain ⟨E⟩ := hZ Z
  exact E.nonempty_of_retract hs i r hir

end Full

end CategoryTheory.Semisimple
