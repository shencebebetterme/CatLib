/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:09:38 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.HomLengthBound
public import CatLib.CategoryTheory.Abelian.IndecomposableDecomposition

/-! # Essential epimorphisms onto simples

Deligne, *Catégories tannakiennes*, §§2.14–2.15. Essentiality is a
minimality condition on an epimorphism. It makes sense before constructing
any projectives. The Hom bound below works over a nonsplit field as well.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits Module
open scoped Classical

variable {C : Type*} [Category* C] [Abelian C]

/-- An epimorphism is essential if no proper subobject of its source
still surjects onto its target. The test with arbitrary maps is equivalent
to the subobject test by image factorization. -/
structure IsEssentialEpi {X Y : C} (p : X ⟶ Y) : Prop where
  epi : Epi p
  epi_of_comp : ∀ {T : C} (f : T ⟶ X), Epi (f ≫ p) → Epi f

namespace IsEssentialEpi

omit [Abelian C] in
theorem id (X : C) : IsEssentialEpi (𝟙 X) :=
  ⟨inferInstance, fun f h => by simpa using h⟩

omit [Abelian C] in
theorem comp {X Y Z : C} {p : X ⟶ Y} {q : Y ⟶ Z}
    (hp : IsEssentialEpi p) (hq : IsEssentialEpi q) : IsEssentialEpi (p ≫ q) := by
  let := hp.epi
  let := hq.epi
  exact ⟨inferInstance, fun f h => hp.epi_of_comp f
    (hq.epi_of_comp (f ≫ p) (by rwa [Category.assoc]))⟩

/-- Restrict an epimorphism to a shortest subobject which still surjects. -/
theorem exists_restriction {X Y : C} (finite : HasFiniteLength X) (p : X ⟶ Y) [Epi p] :
    ∃ (Q : C) (i : Q ⟶ X), Mono i ∧ IsEssentialEpi (i ≫ p) := by
  let candidate (n : ℕ) := ∃ (Q : C) (i : Q ⟶ X) (s : ObjectCompositionSeries Q),
    Mono i ∧ Epi (i ≫ p) ∧ s.length = n
  have ex : ∃ n, candidate n := ⟨_, X, 𝟙 X, finite.some, inferInstance, inferInstance, rfl⟩
  obtain ⟨Q, i, s, mi, ep, len⟩ := Nat.find_spec ex
  refine ⟨Q, i, mi, ep, ?_⟩
  intro T f hf
  let j := Abelian.image.ι f
  have e : Epi ((j ≫ i) ≫ p) := epi_of_epi_fac
    (show Abelian.factorThruImage f ≫ (j ≫ i) ≫ p = f ≫ i ≫ p by simp [j])
  have : IsIso j := by
    by_contra h
    obtain ⟨t,lt⟩ := s.exists_shorter_of_mono j h
    exact lt.not_ge (len.trans_le (Nat.find_min' ex ⟨_, j ≫ i, t, inferInstance, e, rfl⟩))
  have eq : Abelian.factorThruImage f ≫ j = f := by simp [j]
  rw [← eq]
  infer_instance

/-- A simple quotient of P factors through its essential simple quotient S.
This also applies in the opposite of an ind-category, without a chosen
linear structure there. -/
theorem factors {P S T : C} [Simple S] [Simple T] {p : P ⟶ S}
    (hp : IsEssentialEpi p) (f : P ⟶ T) : ∃ g : S ⟶ T, p ≫ g = f := by
  let := hp.epi
  by_cases hf : f = 0
  · exact ⟨0, by simp [hf]⟩
  let := epi_of_nonzero_to_simple hf
  have hz : kernel.ι f ≫ p = 0 := by
    by_contra h
    let := hp.epi_of_comp (kernel.ι f) (epi_of_nonzero_to_simple h)
    exact hf ((cancel_epi (kernel.ι f)).mp (by simp))
  let g := Abelian.epiDesc f p hz
  have hfg : f ≫ g = p := Abelian.comp_epiDesc _ _ _
  let : Epi g := epi_of_epi_fac hfg
  have ng : g ≠ 0 := fun h => id_nonzero S ((cancel_epi g).mp (by simp [h]))
  let := isIso_of_hom_simple ng
  exact ⟨inv g, by simp [← hfg]⟩

variable (k : Type*) [Field k] [Linear k C]

/-- Every map from an essential extension of S to another simple object
factors uniquely through S. -/
def homToSimpleEquiv {P S : C} [Simple S] {p : P ⟶ S} (hp : IsEssentialEpi p)
    (T : C) [Simple T] : (S ⟶ T) ≃ₗ[k] (P ⟶ T) := by
  let := hp.epi
  refine LinearEquiv.ofBijective (Linear.leftComp k T p) ⟨fun _ _ h => (cancel_epi p).mp h, ?_⟩
  exact hp.factors

/-- Deligne 2.15. The sum of the dimensions of Hom(S,T) over the
composition factors T bounds Hom(P,X) uniformly in the essential cover P. -/
theorem hom_bound [LocallyFinite k C] (S X : C) [Simple S] :
    ∃ N : ℕ, ∀ {P : C} {p : P ⟶ S}, IsEssentialEpi p → finrank k (P ⟶ X) ≤ N := by
  obtain ⟨s⟩ := LocallyFinite.finite_length (k := k) X
  induction s with
  | zero h =>
    refine ⟨0, fun {P} _ _ => ?_⟩
    let : Subsingleton (P ⟶ _) := ⟨h.eq_of_tgt⟩
    simp [Module.finrank_zero_of_subsingleton]
  | snoc L ex simple prev ih =>
    obtain ⟨N,le⟩ := ih
    refine ⟨N + finrank k (S ⟶ L.X₃), fun {P p} hp => ?_⟩
    exact (finrank_hom_shortExact_le k P L ex).trans
      (Nat.add_le_add (le hp) (hp.homToSimpleEquiv k L.X₃).finrank_eq.symm.le)

end IsEssentialEpi
end CatLib
