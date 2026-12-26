/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.Lemmas.TensorCat.AndersonMooreVafa
public import Canon.Lemmas.TensorCat.CStar.Inner
public import Canon.Lemmas.TensorCat.FusionSubcategory

@[expose] public section
/-! # C*-categories: isometric decompositions -/

universe v u

open CategoryTheory

namespace TensorCat

open DaggerCategory

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear ℂ D] [IsLocallyFinite ℂ D]
  [IsSemisimple D] [DaggerCategory D]

omit [IsSemisimple D] [DaggerCategory D] in
/-- A morphism between the chosen simple objects of two different classes is zero. -/
theorem SimpleClass.hom_out_eq_zero_of_ne {i j : SimpleClass D} (h : i ≠ j) (f : i.out ⟶ j.out) :
    f = 0 := by
  have : Limits.HasKernels D := IsLocallyFinite.hasKernels ℂ D
  by_contra hf
  have := isIso_of_hom_simple hf
  exact h (SimpleClass.eq_of_nonempty_out_iso ⟨asIso f⟩)

/-- Orthonormal bases `w i` of the morphisms from the chosen simple objects to `Y`, one for each
class `i`, form an isometric decomposition of `Y`: every summand is one of the `w i b`. -/
theorem exists_isometricDecomposition_of_orthonormal (Y : D) {m : SimpleClass D → ℕ}
    (w : ∀ i : SimpleClass D, Fin (m i) → (i.out ⟶ Y))
    (hw₁ : ∀ i a b, w i a ≫ dagger (w i b) = if a = b then 𝟙 i.out else 0)
    (hw₂ : ∀ i (u : i.out ⟶ Y), ∑ a, (u ≫ dagger (w i a)) ≫ w i a = u) :
    ∃ d : IsometricDecomposition Y, ∀ a, ∃ b, d.v a = w (d.cls a) b := by
  classical
  obtain ⟨n, s, ι, π, -, -, hsum⟩ :=
    IsSemisimpleObject.exists_decomposition_out (exists_bicone_simple ℂ Y)
  -- the first occurrences of the classes in the list `s`
  let P : Fin n → Prop := fun j => ∀ j', j' < j → s j' ≠ s j
  have hP : ∀ j₁ : Fin n, ∃ j₀ : Fin n, P j₀ ∧ s j₀ = s j₁ := by
    intro j₁
    have hne : (Finset.univ.filter fun j => s j = s j₁).Nonempty :=
      ⟨j₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    refine ⟨(Finset.univ.filter fun j => s j = s j₁).min' hne, fun j' hj' h => ?_,
      (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2⟩
    have hmem : j' ∈ Finset.univ.filter fun j => s j = s j₁ :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.trans (Finset.mem_filter.mp
        (Finset.min'_mem _ hne)).2⟩
    exact absurd (Finset.min'_le _ j' hmem) (not_le.mpr hj')
  have hPne : ∀ j j' : {j : Fin n // P j}, j ≠ j' → s j.1 ≠ s j'.1 := by
    intro j j' hjj' h
    rcases lt_trichotomy j.1 j'.1 with hlt | heq | hgt
    · exact j'.2 j.1 hlt h
    · exact hjj' (Subtype.ext heq)
    · exact j.2 j'.1 hgt h.symm
  let d : IsometricDecomposition Y :=
    { J := Σ j : {j : Fin n // P j}, Fin (m (s j.1))
      fintype := inferInstance
      decEq := inferInstance
      cls := fun a => s a.1.1
      v := fun a => w (s a.1.1) a.2
      comp_dagger_self := fun a => by rw [hw₁, ite_eq_left rfl]
      comp_dagger_of_ne := by
        rintro ⟨j, x⟩ ⟨j', y⟩ hab
        by_cases hjj' : j = j'
        · subst hjj'
          have hxy : x ≠ y := fun h => hab (by rw [h])
          show w (s j.1) x ≫ dagger (w (s j.1) y) = 0
          rw [hw₁, ite_eq_right hxy]
        · exact SimpleClass.hom_out_eq_zero_of_ne (hPne j j' hjj') _
      sum_dagger_comp := by
        -- the sum fixes every morphism from a chosen simple object of the list
        have key : ∀ (j₁ : Fin n) (u : (s j₁).out ⟶ Y),
            u ≫ ∑ a : (Σ j : {j : Fin n // P j}, Fin (m (s j.1))),
              dagger (w (s a.1.1) a.2) ≫ w (s a.1.1) a.2 = u := by
          intro j₁ u
          obtain ⟨j₀, hj₀, hs⟩ := hP j₁
          revert u
          rw [← hs]
          intro u
          rw [Fintype.sum_sigma, Preadditive.comp_sum,
            Finset.sum_eq_single (⟨j₀, hj₀⟩ : {j : Fin n // P j})]
          · show u ≫ ∑ x, dagger (w (s j₀) x) ≫ w (s j₀) x = u
            rw [Preadditive.comp_sum]
            simp only [← Category.assoc]
            exact hw₂ (s j₀) u
          · intro j _ hj
            rw [Preadditive.comp_sum]
            refine Finset.sum_eq_zero fun x _ => ?_
            rw [← Category.assoc, SimpleClass.hom_out_eq_zero_of_ne (hPne _ _ hj.symm)
              (u ≫ dagger (w (s j.1) x)), Limits.zero_comp]
          · intro h
            exact absurd (Finset.mem_univ _) h
        calc (∑ a : (Σ j : {j : Fin n // P j}, Fin (m (s j.1))),
              dagger (w (s a.1.1) a.2) ≫ w (s a.1.1) a.2)
            = (∑ j, π j ≫ ι j) ≫ ∑ a : (Σ j : {j : Fin n // P j},
                Fin (m (s j.1))),
                  dagger (w (s a.1.1) a.2) ≫ w (s a.1.1) a.2 := by
              rw [hsum, Category.id_comp]
          _ = ∑ j, π j ≫ ι j := by
              rw [Preadditive.sum_comp]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Category.assoc, key j (ι j)]
          _ = 𝟙 Y := hsum }
  exact ⟨d, fun a => ⟨a.2, rfl⟩⟩

end TensorCat
