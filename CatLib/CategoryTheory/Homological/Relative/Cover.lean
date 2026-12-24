/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 02:29:37 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.Essential
public import CatLib.CategoryTheory.Homological.Relative.AllowableExact

/-! # Existence, uniqueness and comparison of relative projective covers

FGS Proposition 2.13(1–2). Existence uses only finite length of
the chosen relatively projective presentation.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Category Limits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {C D : Type*} [Category* C] [Category* D] [Abelian C]
  {U : C ⥤ D} {P Q V : C} {p : P ⟶ V} {q : Q ⟶ V}

open scoped Classical

/-- Restrict the presentation to a subobject of minimal length. -/
theorem exists_essential (U : C ⥤ D) (p : P ⟶ V)
    [IsSplitEpi (U.map p)] (finite : HasFiniteLength P) :
    ∃ (Q : C) (i : Q ⟶ P), Mono i ∧ IsSplitEpi (U.map (i ≫ p)) ∧
      RelativeEssential U (i ≫ p) := by
  let F (n : ℕ) := ∃ (Q : C) (i : Q ⟶ P), Mono i ∧ IsSplitEpi (U.map (i ≫ p)) ∧
    ∃ s : ObjectCompositionSeries Q, s.length = n
  have ex : ∃ n, F n :=
    ⟨_, P, 𝟙 P, inferInstance, by rw [id_comp]; infer_instance, finite.some, rfl⟩
  obtain ⟨Q, i, hi, hs, s, hn⟩ := Nat.find_spec ex
  refine ⟨Q, i, hi, hs, ?_⟩
  intro X j hj h
  by_contra hniso
  obtain ⟨t, ht⟩ := s.exists_shorter_of_mono j hniso
  apply (Nat.not_le_of_lt (ht.trans_eq hn))
  exact Nat.find_min' ex ⟨X, j ≫ i, inferInstance, by rwa [assoc], t, rfl⟩

omit [Abelian C] in
/-- Normalize a pair of lifts so the inclusion followed by the retraction
is exactly the identity. -/
theorem RightMinimal.retract (m : RightMinimal p)
    (i : P ⟶ Q) (hi : i ≫ q = p) (f : Q ⟶ P) (hf : f ≫ p = q) :
    ∃ r : Retract P Q, r.i = i ∧ r.r ≫ p = q := by
  have fix : (i ≫ f) ≫ p = p := by rw [assoc, hf, hi]
  have := m _ fix
  have e : inv (i ≫ f) ≫ p = p := by
    apply (cancel_epi (i ≫ f)).mp
    rw [IsIso.hom_inv_id_assoc, fix]
  refine ⟨⟨i, f ≫ inv (i ≫ f), ?_⟩, rfl, ?_⟩
  · rw [← assoc, IsIso.hom_inv_id]
  · change (f ≫ inv (i ≫ f)) ≫ p = q
    rw [assoc, e, hf]

theorem exists_cover_retract (hp : IsProjectiveRelativeTo U P) (p : P ⟶ V)
    [IsSplitEpi (U.map p)] (finite : HasFiniteLength P) :
    ∃ (Q : C) (r : Retract Q P), IsRelativeCover U (r.i ≫ p) := by
  obtain ⟨Q, i, hi, hs, he⟩ := exists_essential U p finite
  obtain ⟨f, hf⟩ := hp (i ≫ p) p
  obtain ⟨r, hr, _⟩ := (he.minimal (finite.of_mono i)).retract i rfl f hf
  exact ⟨Q, r, by rw [hr]; exact ⟨hp.of_retract r, hs, he⟩⟩

theorem exists_relativeCover {L : D ⥤ C} (a : L ⊣ U) (V : C)
    (finite : HasFiniteLength (L.obj (U.obj V))) :
    ∃ (P : C) (p : P ⟶ V), IsRelativeCover U p := by
  let : IsSplitEpi (U.map (a.counit.app V)) :=
    IsSplitEpi.mk' ⟨a.unit.app (U.obj V), a.right_triangle_components V⟩
  obtain ⟨P, r, hr⟩ := exists_cover_retract (Bar.projective_free a (U.obj V)) (a.counit.app V) finite
  exact ⟨P, _, hr⟩

namespace IsRelativeCover

theorem minimal (c : IsRelativeCover U p) (finite : HasFiniteLength P) :
    RightMinimal p := by
  have := c.split
  exact c.essential.minimal finite

theorem retract (c : IsRelativeCover U p) (finite : HasFiniteLength P)
    (hq : IsProjectiveRelativeTo U Q) (q : Q ⟶ V) [IsSplitEpi (U.map q)] :
    ∃ r : Retract P Q, r.i ≫ q = p ∧ r.r ≫ p = q := by
  have := c.split
  obtain ⟨i, hi⟩ := c.projective q p
  obtain ⟨f, hf⟩ := hq p q
  obtain ⟨r, hr, hr'⟩ := (c.minimal finite).retract i hi f hf
  exact ⟨r, hr.symm ▸ hi, hr'⟩

theorem exists_iso (c : IsRelativeCover U p) (finite : HasFiniteLength P)
    (d : IsRelativeCover U q) : ∃ e : P ≅ Q, e.hom ≫ q = p := by
  have := d.split
  obtain ⟨r, hi, _⟩ := c.retract finite d.projective q
  have hm : Mono r.i := mono_of_mono_fac r.retract
  have hs : IsSplitEpi (U.map (r.i ≫ q)) := by rw [hi]; exact c.split
  have := d.essential r.i
  exact ⟨asIso r.i, hi⟩

theorem sequence (c : IsRelativeCover U p) [U.Faithful] :
    AllowableExact U (kernel.ι p) p := by
  have := c.split
  have : Epi p := U.epi_of_epi_map inferInstance
  exact ⟨kernel.condition _, { exact := ShortComplex.exact_kernel p }, c.split⟩

end IsRelativeCover

/-- An allowable direct summand of minimal length is isomorphic over
the target to the cover. This applies in particular to the counit. -/
theorem IsRelativeCover.iso_minimal_summand (c : IsRelativeCover U p)
    (finite : HasFiniteLength P) {R : C} (π : R ⟶ V) (hp : IsProjectiveRelativeTo U R)
    (r : Retract Q R) [IsSplitEpi (U.map (r.i ≫ π))] (s : ObjectCompositionSeries Q)
    (least : ∀ (X : C) (e : Retract X R), IsSplitEpi (U.map (e.i ≫ π)) →
      ∀ u : ObjectCompositionSeries X, s.length ≤ u.length) :
    ∃ f : P ≅ Q, f.hom ≫ r.i ≫ π = p := by
  obtain ⟨e, he, _⟩ := c.retract finite (hp.of_retract r) (r.i ≫ π)
  have : IsIso e.i := by
    by_contra hi
    obtain ⟨u, hu⟩ := s.exists_shorter_of_mono e.i hi
    exact hu.not_ge (least P (e.trans r) (by
      rw [Retract.trans_i, assoc, he]
      exact c.split) u)
  exact ⟨asIso e.i, he⟩

end CatLib
