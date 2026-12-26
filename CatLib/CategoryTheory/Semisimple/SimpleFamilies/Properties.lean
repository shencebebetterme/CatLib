/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
Additional results from quantum-topology, Lemmas.Semisimple.Multiplicity.
-/
module
public import CatLib.CategoryTheory.Semisimple.SimpleFamilies

@[expose] public section
/-! # Multiplicities in semisimple objects -/

open CategoryTheory CategoryTheory.Limits Module

universe v u

namespace CategoryTheory.Semisimple

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

section Biproduct

variable {ι : Type} [Fintype ι] (S : ι → C) [HasBiproduct S]

/-- A family of maps on endomorphisms that is additive and cyclic (`τ (f ≫ g) = τ (g ≫ f)` for
`f : A ⟶ B`, `g : B ⟶ A`) is additive over a finite biproduct: its value on an endomorphism is
the sum of its values on the diagonal blocks. -/
theorem cyclic_biproduct {M : Type*} [AddCommMonoid M] (τ : ∀ A : C, (A ⟶ A) → M)
    (hzero : ∀ A : C, τ A 0 = 0)
    (hadd : ∀ (A : C) (f g : A ⟶ A), τ A (f + g) = τ A f + τ A g)
    (hcyc : ∀ (A B : C) (f : A ⟶ B) (g : B ⟶ A), τ A (f ≫ g) = τ B (g ≫ f))
    (f : ⨁ S ⟶ ⨁ S) :
    τ (⨁ S) f = ∑ i, τ (S i) (biproduct.ι S i ≫ f ≫ biproduct.π S i) := by
  have hsum : ∀ (s : Finset ι) (g : ι → (⨁ S ⟶ ⨁ S)),
      τ (⨁ S) (∑ i ∈ s, g i) = ∑ i ∈ s, τ (⨁ S) (g i) := by
    classical
    intro s g
    induction s using Finset.induction_on with
    | empty => simp [hzero]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, ih]
  calc τ (⨁ S) f = τ (⨁ S) (∑ i, (f ≫ biproduct.π S i) ≫ biproduct.ι S i) := by
        simp only [Category.assoc]
        rw [← Preadditive.comp_sum, biproduct.total, Category.comp_id]
    _ = ∑ i, τ (⨁ S) ((f ≫ biproduct.π S i) ≫ biproduct.ι S i) := hsum _ _
    _ = ∑ i, τ (S i) (biproduct.ι S i ≫ f ≫ biproduct.π S i) :=
        Finset.sum_congr rfl fun i _ => hcyc _ _ _ _

variable [IsAlgClosed k] [HasKernels C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]

end Biproduct

section Decomposition

variable [IsAlgClosed k] [HasKernels C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
variable {ι : Type} [Fintype ι] {S : ι → C} [HasBiproduct S] [∀ i, Simple (S i)] {A : C}

/-- If a simple object `W` occurs exactly once in an object `A` isomorphic to a finite biproduct
of simple objects, then the composite of nonzero morphisms `W ⟶ A` and `A ⟶ W` is nonzero. -/
theorem comp_ne_zero_of_finrank_eq_one (e : A ≅ ⨁ S) (W : C) [Simple W]
    (h : finrank k (W ⟶ A) = 1) {f : W ⟶ A} {g : A ⟶ W} (hf : f ≠ 0) (hg : g ≠ 0) :
    f ≫ g ≠ 0 := by
  classical
  have h' : finrank k (A ⟶ W) = 1 := (finrank_hom_comm_of_iso_biproduct e W).symm.trans h
  have h'' : finrank k (W ⟶ A) = 1 := h
  rw [finrank_hom_of_iso_biproduct e] at h
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (h ▸ Nat.one_pos)
  obtain ⟨j⟩ := (Finset.mem_filter.mp hi).2
  -- a split inclusion and projection through the summand `S i ≅ W`
  set f₀ : W ⟶ A := j.hom ≫ biproduct.ι S i ≫ e.inv with hf₀
  set g₀ : A ⟶ W := e.hom ≫ biproduct.π S i ≫ j.inv with hg₀
  have h₀ : f₀ ≫ g₀ = 𝟙 W := by simp [hf₀, hg₀]
  obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' (K := k) f hf).mp h'' f₀
  obtain ⟨b, hb⟩ := (finrank_eq_one_iff_of_nonzero' (K := k) g hg).mp h' g₀
  intro hfg
  have : (𝟙 W : W ⟶ W) = 0 := by
    rw [← h₀, ← ha, ← hb]
    simp [hfg]
  exact id_nonzero W this

/-- **Additivity of a cyclic trace over simple classes.** Let `τ` be an additive cyclic family
of maps on endomorphisms, let `rep` be a family of pairwise non-isomorphic simple objects such
that every simple object is isomorphic to a member, and let `A` be isomorphic to a finite
biproduct of simple objects. Then `τ A (𝟙 A)` is the sum over the family of the multiplicity
`dim Hom(rep w, A)` times `τ (rep w) (𝟙 (rep w))`. -/
theorem cyclic_id_eq_sum_finrank {M : Type*} [AddCommMonoid M] (τ : ∀ A : C, (A ⟶ A) → M)
    (hzero : ∀ A : C, τ A 0 = 0)
    (hadd : ∀ (A : C) (f g : A ⟶ A), τ A (f + g) = τ A f + τ A g)
    (hcyc : ∀ (A B : C) (f : A ⟶ B) (g : B ⟶ A), τ A (f ≫ g) = τ B (g ≫ f))
    {I : Type*} [Fintype I] (rep : I → C) [∀ w, Simple (rep w)]
    (hcomplete : ∀ X : C, Simple X → ∃ w, Nonempty (X ≅ rep w))
    (hirred : ∀ w w', Nonempty (rep w ≅ rep w') → w = w')
    (e : A ≅ ⨁ S) :
    τ A (𝟙 A) = ∑ w, finrank k (rep w ⟶ A) • τ (rep w) (𝟙 (rep w)) := by
  classical
  choose w hw using fun i => hcomplete (S i) inferInstance
  have hiso : ∀ (X Y : C), Nonempty (X ≅ Y) → τ X (𝟙 X) = τ Y (𝟙 Y) := by
    rintro X Y ⟨j⟩
    rw [← j.hom_inv_id, hcyc, j.inv_hom_id]
  have hmult : ∀ v, finrank k (rep v ⟶ A) = (Finset.univ.filter fun i => w i = v).card := by
    intro v
    rw [finrank_hom_of_iso_biproduct e]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j⟩
      exact hirred _ _ ⟨(hw i).some.symm ≪≫ j.symm⟩
    · rintro rfl
      exact ⟨(hw i).some.symm⟩
  calc τ A (𝟙 A) = τ (⨁ S) (𝟙 _) := hiso _ _ ⟨e⟩
    _ = ∑ i, τ (S i) (𝟙 _) := by
        rw [cyclic_biproduct S τ hzero hadd hcyc]
        simp
    _ = ∑ i, τ (rep (w i)) (𝟙 _) := Finset.sum_congr rfl fun i _ => hiso _ _ (hw i)
    _ = ∑ v, ∑ i ∈ Finset.univ.filter (fun i => w i = v), τ (rep v) (𝟙 _) :=
        (Finset.sum_fiberwise' Finset.univ w fun v => τ (rep v) (𝟙 (rep v))).symm
    _ = ∑ v, finrank k (rep v ⟶ A) • τ (rep v) (𝟙 (rep v)) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_const, hmult]

end Decomposition

end CategoryTheory.Semisimple
