/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.Topology.Pachner.SphereLinks
public import CatLib.Topology.Pachner.StellarCoordinates

/-! # Bistellar moves preserve the PL type of a finite complex

Starring the two exchanged faces gives a common subdivision. The
barycentre map realises it on either side. The resulting equivalence
extends across a finite zigzag with simplicial isomorphisms.
-/

@[expose] public section
open Finset PreAbstractSimplicialComplex Geometry.SimplicialComplex

namespace PreAbstractSimplicialComplex

variable {ι : Type*} [DecidableEq ι]

/-- A bistellar flip of a finite complex stays finite. -/
theorem finite_faces_bistellarFlip {P : PreAbstractSimplicialComplex ι} (hP : P.faces.Finite)
    (A B : Finset ι) : (P.bistellarFlip A B).faces.Finite :=
  (hP.sep _).union (Set.Finite.subset (A ∪ B).powerset.finite_toSet
    fun _ ht => Finset.mem_powerset.2 ht.2.1)

/-- The standard realisation of a stellar subdivision is PL equivalent to the original. -/
theorem nonempty_plEquiv_stellarSubdivision {P : PreAbstractSimplicialComplex ι}
    (hP : P.faces.Finite) {A : Finset ι} (hA : A ∈ P.faces) :
    Nonempty (PLEquiv ((P.map some).stellarSubdivision (A.image some) none).realization
      P.realization) := by
  have hh : (P.map some).IsStellarSubdivision
      ((P.map some).stellarSubdivision (A.image some) none) := by
    refine ⟨_, ⟨_, hA, rfl⟩, none, ?_, rfl⟩
    rintro _ ⟨t, _, rfl⟩
    simp
  have hf := (Pachner.finite_and_chain_of_isStellarSubdivision hh (Or.inl (hP.image _))).2.1
  exact ⟨PLEquiv.ofLinearBijOn (finite_faces_realisation hf) (finite_faces_realisation hP) _
    (bijOn_barycentreMap (P.isRelLowerSet_faces hA).1)⟩

/-- The two starrings of the sides of a bistellar move are the same complex. -/
theorem IsBistellarPair.stellarSubdivision_eq {P : PreAbstractSimplicialComplex ι}
    {A B : Finset ι} (h : P.IsBistellarPair A B) :
    (P.map some).stellarSubdivision (A.image some) none =
      ((P.bistellarFlip A B).map some).stellarSubdivision (B.image some) none := by
  classical
  obtain ⟨hA, hB, hAB, hBP, hlk⟩ := h
  have hAne : A.Nonempty := (P.isRelLowerSet_faces hA).1
  have hPs : ∀ (R : PreAbstractSimplicialComplex ι) (t : Finset ι),
      t.image some ∈ (R.map some).faces ↔ t ∈ R.faces := fun R t =>
    (Finset.image_injective (Option.some_injective ι)).mem_set_image
  have hsub : ∀ s t : Finset ι, s.image some ⊆ t.image some ↔ s ⊆ t := fun s t =>
    Finset.image_subset_image_iff (Option.some_injective ι)
  have hBsub : ∀ t ∈ P.faces, ¬ B ⊆ t := fun t ht hBt =>
    hBP ((P.isRelLowerSet_faces ht).2 hBt hB)
  -- a set containing neither side spans a face with `A` exactly when it lies in `A ∪ B`
  have hstar : ∀ u : Finset ι, (A ∪ u ∈ P.faces ↔ u ⊆ A ∪ B ∧ ¬ B ⊆ u) := by
    intro u
    rcases (u \ A).eq_empty_or_nonempty with hu | hu
    · have hu' : u ⊆ A := sdiff_eq_empty_iff_subset.1 hu
      rw [union_eq_left.2 hu']
      exact iff_of_true hA ⟨hu'.trans subset_union_left, fun hBu => hB.ne_empty
        ((disjoint_self_iff_empty B).1 (hAB.mono_left (hBu.trans hu')))⟩
    · have h1 := hlk (u \ A) hu disjoint_sdiff
      rw [union_sdiff_self_eq_union] at h1
      rw [h1]
      refine ⟨fun hss => ⟨?_, fun hBu => hss.2 fun x hx => mem_sdiff.2
        ⟨hBu hx, disjoint_right.1 hAB hx⟩⟩, fun ⟨h2, h3⟩ => ⟨sdiff_le_iff.2 h2, fun hsub' =>
        h3 (hsub'.trans sdiff_subset)⟩⟩
      exact sdiff_le_iff.1 hss.1
  have hflip : ∀ u : Finset ι, B ∪ u ∈ (P.bistellarFlip A B).faces ↔ u ⊆ A ∪ B ∧ ¬ A ⊆ u := by
    intro u
    constructor
    · rintro (⟨hu, -⟩ | ⟨-, hu, hAu⟩)
      · exact absurd subset_union_left (hBsub _ hu)
      · exact ⟨subset_union_right.trans hu, fun h => hAu (h.trans subset_union_right)⟩
    · rintro ⟨hu, hAu⟩
      refine Or.inr ⟨hB.mono subset_union_left, union_subset subset_union_right hu,
        fun hAu' => hAu fun x hx => ?_⟩
      exact (mem_union.1 (hAu' hx)).resolve_left (disjoint_left.1 hAB hx)
  have hold : ∀ t : Finset ι, (t ∈ P.faces ∧ ¬ A ⊆ t) ↔
      (t ∈ (P.bistellarFlip A B).faces ∧ ¬ B ⊆ t) := by
    intro t
    constructor
    · rintro ⟨ht, hAt⟩
      exact ⟨Or.inl ⟨ht, hAt⟩, hBsub t ht⟩
    · rintro ⟨⟨ht, hAt⟩ | ⟨hne, ht, hAt⟩, hBt⟩
      · exact ⟨ht, hAt⟩
      · exact ⟨(P.isRelLowerSet_faces ((hstar t).2 ⟨ht, hBt⟩)).2 subset_union_right hne, hAt⟩
  refine PreAbstractSimplicialComplex.ext (Set.ext fun s => ?_)
  constructor
  · rintro (⟨⟨t, ht, rfl⟩, hAs⟩ | ⟨u, ⟨hu, hAu⟩, rfl⟩)
    · obtain ⟨h1, h2⟩ := (hold t).1 ⟨ht, mt (hsub A t).2 hAs⟩
      exact Or.inl ⟨(hPs _ t).2 h1, mt (hsub B t).1 h2⟩
    · obtain ⟨w, hw, hwu⟩ := hu
      obtain ⟨v, -, rfl⟩ : ∃ v ⊆ w, v.image some = u :=
        Finset.subset_image_iff.1 (subset_union_right.trans hwu.symm.subset)
      rw [← Finset.image_union] at hwu
      obtain rfl := Finset.image_injective (Option.some_injective ι) hwu
      obtain ⟨h1, h2⟩ := (hstar v).1 hw
      refine Or.inr ⟨v.image some, ⟨?_, mt (hsub B v).1 h2⟩, rfl⟩
      rw [← Finset.image_union, hPs, hflip]
      exact ⟨h1, mt (hsub A v).2 hAu⟩
  · rintro (⟨⟨t, ht, rfl⟩, hBs⟩ | ⟨u, ⟨hu, hBu⟩, rfl⟩)
    · obtain ⟨h1, h2⟩ := (hold t).2 ⟨ht, mt (hsub B t).2 hBs⟩
      exact Or.inl ⟨(hPs _ t).2 h1, mt (hsub A t).1 h2⟩
    · obtain ⟨w, hw, hwu⟩ := hu
      obtain ⟨v, -, rfl⟩ : ∃ v ⊆ w, v.image some = u :=
        Finset.subset_image_iff.1 (subset_union_right.trans hwu.symm.subset)
      rw [← Finset.image_union] at hwu
      obtain rfl := Finset.image_injective (Option.some_injective ι) hwu
      obtain ⟨h1, h2⟩ := (hflip v).1 hw
      refine Or.inr ⟨v.image some, ⟨?_, mt (hsub A v).1 h2⟩, rfl⟩
      rw [← Finset.image_union, hPs, hstar]
      exact ⟨h1, mt (hsub B v).2 hBu⟩

/-- The other side of a bistellar pair is a face of the new complex. -/
theorem IsBistellarPair.mem_bistellarFlip {P : PreAbstractSimplicialComplex ι} {A B : Finset ι}
    (h : P.IsBistellarPair A B) : B ∈ (P.bistellarFlip A B).faces :=
  Or.inr ⟨h.2.1, subset_union_right, fun hAB => (P.isRelLowerSet_faces h.1).1.ne_empty
    ((disjoint_self_iff_empty A).1 (h.2.2.1.mono_right hAB))⟩

/-- **A bistellar move keeps the piecewise linear homeomorphism type.** -/
theorem IsBistellarPair.nonempty_plEquiv {P : PreAbstractSimplicialComplex ι} {A B : Finset ι}
    (hP : P.faces.Finite) (h : P.IsBistellarPair A B) :
    Nonempty (PLEquiv (onFinsupp (𝕜 := ℝ) P) (onFinsupp (𝕜 := ℝ) (P.bistellarFlip A B))) := by
  obtain ⟨e₁⟩ := nonempty_plEquiv_stellarSubdivision hP h.1
  obtain ⟨e₂⟩ :=
    nonempty_plEquiv_stellarSubdivision (finite_faces_bistellarFlip hP A B) h.mem_bistellarFlip
  rw [← h.stellarSubdivision_eq] at e₂
  exact ⟨e₁.symm.trans e₂⟩

end PreAbstractSimplicialComplex

namespace Pachner

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

/-- A simplicial isomorphism transports finiteness and PL type. -/
theorem finite_and_nonempty_plEquiv_of_isIsomorphic {X : PreAbstractSimplicialComplex V}
    {Y : PreAbstractSimplicialComplex W} (hX : X.faces.Finite) (h : X.IsIsomorphic Y) :
    Y.faces.Finite ∧ Nonempty (PLEquiv X.realization Y.realization) := by
  classical
  have : Finite X.vertices := finite_subtype_singleton_mem hX
  have : Finite Y.vertices := Finite.of_equiv _ h.choose
  have hy {t : Finset W} (ht : t ∈ Y.faces) (i : W) (hi : i ∈ t) : i ∈ Y.vertices :=
    (Y.isRelLowerSet_faces ht).2 (singleton_subset_iff.mpr hi) (singleton_nonempty _)
  have hY : Y.faces.Finite := by
    refine ((Set.finite_univ (α := Finset Y.vertices)).image
      (fun s => s.map (Function.Embedding.subtype _))).subset ?_
    exact fun t ht => ⟨_, Set.mem_univ _, subtype_map_of_mem (hy ht)⟩
  refine ⟨hY, ?_⟩
  cases isEmpty_or_nonempty V with
  | inl hv =>
    have h₁ : X.realization.space = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun x hx => ?_
      obtain ⟨s, hs, -⟩ := (mem_space_onFinsupp _ _).mp hx
      exact hv.false (X.isRelLowerSet_faces hs).1.choose
    have h₂ : Y.realization.space = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun y hy' => ?_
      obtain ⟨t, ht, -⟩ := (mem_space_onFinsupp _ _).mp hy'
      obtain ⟨i, hi⟩ := (Y.isRelLowerSet_faces ht).1
      exact hv.false (h.choose.symm ⟨i, hy ht i hi⟩ : V)
    refine ⟨PLEquiv.ofLinearBijOn (finite_faces_realisation hX) (finite_faces_realisation hY) 0 ?_⟩
    rw [h₁, h₂]
    exact Set.bijOn_empty _
  | inr hv =>
    obtain ⟨f, hf, he⟩ := exists_rename_of_isIsomorphic h
    have eq : X = Y.map f := augment_injective (by rwa [augment_map])
    obtain ⟨e⟩ := nonempty_plEquiv_of_injOn hY hf (congrArg faces eq)
    exact ⟨e.symm⟩

/-- The complexes along a chain of moves and isomorphisms stay finite and piecewise linearly
homeomorphic. -/
theorem finite_and_nonempty_plEquiv_of_chain {n : ℕ} {K K' : PreAbstractSimplicialComplex V}
    (hK : K.faces.Finite)
    (h : Relation.ReflTransGen (fun X Y =>
      IsBistellarMoveOfDim n X Y ∨ IsBistellarMoveOfDim n Y X ∨ IsIsomorphic X Y) K K') :
    K'.faces.Finite ∧ Nonempty (PLEquiv (onFinsupp (𝕜 := ℝ) K) (onFinsupp (𝕜 := ℝ) K')) := by
  induction h with
  | refl => exact ⟨hK, nonempty_plEquiv_of_injOn hK (f := id) (Set.injOn_id _) (by simp)⟩
  | @tail X Y _ hstep ih =>
    obtain ⟨hX, ⟨e⟩⟩ := ih
    rw [isBistellarMoveOfDim_iff, isBistellarMoveOfDim_iff] at hstep
    rcases hstep with ⟨A, B, hAB, -, rfl⟩ | ⟨A, B, hAB, -, hXY⟩ | hiso
    · obtain ⟨e'⟩ := hAB.nonempty_plEquiv hX
      exact ⟨finite_faces_bistellarFlip hX A B, ⟨e.trans e'⟩⟩
    · subst hXY
      have hY : Y.faces.Finite := by
        refine ((hX.union (A ∪ B).powerset.finite_toSet)).subset fun t ht => ?_
        by_cases hAt : A ⊆ t
        · refine Or.inr (Finset.mem_powerset.2 ?_)
          rcases (t \ A).eq_empty_or_nonempty with h0 | h0
          · exact (Finset.sdiff_eq_empty_iff_subset.1 h0).trans Finset.subset_union_left
          · have := (hAB.2.2.2.2 (t \ A) h0 Finset.disjoint_sdiff).1
              (by rwa [Finset.union_sdiff_of_subset hAt])
            exact sdiff_le_iff.1 this.1
        · exact Or.inl (Or.inl ⟨ht, hAt⟩)
      obtain ⟨e'⟩ := hAB.nonempty_plEquiv hY
      exact ⟨hY, ⟨e.trans e'.symm⟩⟩
    · obtain ⟨hY, ⟨e'⟩⟩ := finite_and_nonempty_plEquiv_of_isIsomorphic hX hiso
      exact ⟨hY, ⟨e.trans e'⟩⟩

/-- A zigzag of flips and isomorphisms induces a PL equivalence (R975).
No manifold or dimension bound is required beyond finiteness of the source. -/
theorem nonempty_plEquiv_of_bistellar_chain {n : ℕ}
    {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex W}
    (hK : K.faces.Finite)
    (h : ∃ K' : PreAbstractSimplicialComplex V,
      Relation.ReflTransGen (fun X Y =>
        IsBistellarMoveOfDim n X Y ∨ IsBistellarMoveOfDim n Y X ∨ IsIsomorphic X Y) K K' ∧
      IsIsomorphic K' L) : Nonempty (PLEquiv K.realization L.realization) := by
  obtain ⟨K', hchain, hiso⟩ := h
  obtain ⟨hK', ⟨e⟩⟩ := finite_and_nonempty_plEquiv_of_chain hK hchain
  obtain ⟨-, ⟨e'⟩⟩ := finite_and_nonempty_plEquiv_of_isIsomorphic hK' hiso
  exact ⟨e.trans e'⟩

end Pachner
