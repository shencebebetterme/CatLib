/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 03:13:21 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LeftColumns

/-! # Projections contractive on all simple columns

A family of linear operators on the simple columns is realized by one
morphism. Apply this to norm-preserving retractions onto the column
spaces of an arbitrary subobject. For the norms coming from word frames
the required block bases are supplied by the coordinate embedding.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.WordCoordinates
open CategoryTheory MonoidalCategory Limits FusionCenter Semisimple Module
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)] {U W : C}

theorem realize_columns
    (R : ∀ i : SimpleClass C, (i.rep ⟶ W) →ₗ[k] (i.rep ⟶ U)) :
    ∃ r : W ⟶ U, ∀ i (x : i.rep ⟶ W), x ≫ r = R i x := by
  let b (i : SimpleClass C) := finBasis k (i.rep ⟶ W)
  let f (i : SimpleClass C) := ∑ j, projectionOfBasis k i (b i) j ≫ R i (b i j)
  refine ⟨∑ i, f i, fun i x => ?_⟩
  rw [Preadditive.comp_sum, Finset.sum_eq_single i]
  · unfold f
    rw [Preadditive.comp_sum]
    simp_rw [← Category.assoc, comp_projectionOfBasis, Linear.smul_comp, Category.id_comp]
    simpa only [map_sum, map_smul] using congrArg (R i) ((b i).sum_repr x)
  · intro a _ hne
    unfold f
    rw [Preadditive.comp_sum]
    apply Finset.sum_eq_zero
    intro j _
    have h : x ≫ projectionOfBasis k a (b a) j = 0 := by
      by_contra hn
      have := isIso_of_hom_simple hn
      exact hne (by simpa only [SimpleClass.of_rep] using
        (SimpleClass.of_eq_iff.mpr ⟨asIso (x ≫ projectionOfBasis k a (b a) j)⟩).symm)
    rw [← Category.assoc, h, zero_comp]
  · simp

variable {Word : C → Prop} {s : WordMoves Word} {p : PivotalStructure C}
    {v : AbsoluteValue k ℝ≥0} (t : WordCoordinates s p v)
    {D : SimpleClass C → C} (u : ∀ a, D a ⟶ a.rep) [∀ a, Epi (u a)]

theorem left_projection (hb : t.BlockBases (D := D) W) (i : U ⟶ W) [Mono i] :
    ∃ r : W ⟶ U, i ≫ r = 𝟙 U ∧ t.ColumnContraction u (r ≫ i) := by
  choose n b h using t.column_basis u hb
  let j (a : SimpleClass C) := Linear.rightComp k a.rep i
  have hj (a) : Function.Injective (j a) := fun _ _ he => (cancel_mono i).mp he
  choose R hr he using fun a => retraction_on_orthonormal v t.norm_nonarchimedean
    (fun x => t.b (u a ≫ x)) (b a) (h a) (j a) (hj a)
  obtain ⟨r, hR⟩ := realize_columns R
  refine ⟨r, ?_, ?_⟩
  · apply hom_ext_from_simple k
    intro a x
    rw [← Category.assoc, hR, Category.comp_id]
    exact hr a x
  · intro a x
    rw [← Category.assoc x, hR]
    exact he a x

omit [Fintype (SimpleClass C)] in
theorem blockBases_of_frame {I : Type*} [Fintype I] {F : I → C}
    (frame : WordFrame Word F p v)
    (ht : frame.toBlockNorm = BlockNorm.ofFinite F p v t.norm_nonarchimedean)
    (hb : ∀ {A B}, Word A → Word B → ∀ f : A ⟶ B, t.b f = frame.b f)
    (hw : Word W) (hd : ∀ a, Word (D a)) : t.BlockBases (D := D) W := by
  intro a
  obtain ⟨n, f, hf, h⟩ := frame.exists_embedding t.norm_nonarchimedean ht (hd a) hw
  let q (z : Fin n → k) := Finset.univ.sup fun i => v (z i)
  obtain ⟨m, b, he⟩ := orthonormal_of_injective v t.norm_nonarchimedean q
    (Pi.basisFun k (Fin n)) (fun _ => by simp [q]) f hf
  exact ⟨m, b, fun x => (hb (hd a) hw x).trans ((h x).trans (he x))⟩

end CatLib.Frobenius.WordCoordinates
