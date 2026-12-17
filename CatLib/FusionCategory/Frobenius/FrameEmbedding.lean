/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 21:28:38 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FixedBlocks
public import CatLib.FusionCategory.Frobenius.CoordinateExtension

/-! # Coordinate realization of the fixed-block norm on word maps

Each pair of frame labels contributes a finite list of scalar coordinates
of the corresponding matrix entry. Reading all of them embeds the word
Hom space isometrically into a finite coordinate space. This includes
empty frames and zero-dimensional block Hom spaces.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.WordFrame
open CategoryTheory MonoidalCategory Module
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    {I : Type*} [Fintype I] {F : I → C} {Word : C → Prop} {p : PivotalStructure C}
    {v : AbsoluteValue k ℝ≥0} {A B : C} (t : WordFrame Word F p v)
    (hv : IsNonarchimedean v) (ht : t.toBlockNorm = BlockNorm.ofFinite F p v hv)
    (ha : Word A) (hb : Word B)

include ht ha hb

/-- Simultaneously read the coordinates of all entries in the two chosen frames. -/
theorem exists_embedding :
    ∃ n : ℕ, ∃ f : (A ⟶ B) →ₗ[k] (Fin n → k), Function.Injective f ∧
      ∀ x, t.b x = Finset.univ.sup fun j => v (f x j) := by
  let a := t.frame ha
  let b := t.frame hb
  let J := Σ ij : Fin a.size × Fin b.size,
    Fin (finrank k (F (a.label ij.1) ⟶ F (b.label ij.2)))
  let c (l : J) : (A ⟶ B) →ₗ[k] k :=
    ((finBasis k (F (a.label l.1.1) ⟶ F (b.label l.1.2))).coord l.2).comp
      ((Linear.leftComp k _ (a.ι l.1.1)).comp (Linear.rightComp k _ (b.π l.1.2)))
  let e := Fintype.equivFin J
  let f := LinearMap.pi (fun i => c (e.symm i))
  have hq {i j : I} (g : F i ⟶ F j) : t.q g = BlockNorm.coordNorm v g := by
    rw [ht]
    rfl
  have he (x : A ⟶ B) : t.b x = Finset.univ.sup fun j => v (f x j) := by
    apply le_antisymm
    · rw [t.b_le_iff ha hb]
      intro i j
      rw [hq]
      apply Finset.sup_le
      intro r _
      let l : J := ⟨(i, j), r⟩
      have h := Finset.le_sup (f := fun z => v (f x z)) (Finset.mem_univ (e l))
      change v (c (e.symm (e l)) x) ≤ _ at h
      rw [e.symm_apply_apply] at h
      exact h
    · apply Finset.sup_le
      intro z _
      let l := e.symm z
      have h := t.entry_le_b ha hb x l.1.1 l.1.2
      rw [hq] at h
      exact (BlockNorm.coord_le v (a.entry b x l.1.1 l.1.2) l.2).trans h
  refine ⟨Fintype.card J, f, ?_, he⟩
  intro x y h
  by_contra hn
  have hp := t.b_pos ha hb (x - y) (sub_ne_zero.mpr hn)
  rw [he, map_sub, h, sub_self] at hp
  simp at hp

/-- The coordinate norm on a word Hom space admits an orthonormal basis. -/
theorem exists_orthonormal :
    ∃ (n : ℕ) (b : Basis (Fin n) k (A ⟶ B)),
      ∀ x, t.b x = Finset.univ.sup fun i => v (b.repr x i) := by
  obtain ⟨n, f, hf, he⟩ := t.exists_embedding hv ht ha hb
  let q (x : Fin n → k) := Finset.univ.sup fun i => v (x i)
  have hq (x : Fin n → k) :
      q x = Finset.univ.sup fun i => v ((Pi.basisFun k (Fin n)).repr x i) := by
    simp [q]
  obtain ⟨m, b, h⟩ := orthonormal_of_injective v hv q (Pi.basisFun k (Fin n)) hq f hf
  exact ⟨m, b, fun x => (he x).trans (h x)⟩

end CatLib.Frobenius.WordFrame
