/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 21:38:16 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SourceFrames
public import CatLib.FusionCategory.Frobenius.CoordinateExtension
import CatLib.TensorCategory.Pivotal.PivotalIntegrality
import Mathlib.RingTheory.Valuation.Integral

/-! # Uniformly bounded frames from the simple column spaces

The frame of §6 of Hexagon 2612.01644v2 is indexed by the disjoint
union of orthonormal bases of the simple column spaces. Cyclicity
turns the test for a composition-dual row into the corresponding
coordinate multiplied by the pivotal dimension of its simple label.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BlockFrame
open CategoryTheory MonoidalCategory Limits FusionCenter Semisimple Module
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] [IsAlgClosed k] {D : Type*} [Category* D] [FusionCategory k D]
    {X : D} {n : SimpleClass D → ℕ} (b : ∀ i : SimpleClass D, Basis (Fin (n i)) k (i.rep ⟶ X))

theorem off_basis (u w : Σ i : SimpleClass D, Fin (n i)) (hne : u ≠ w) :
    b u.1 u.2 ≫ projectionOfBasis k w.1 (b w.1) w.2 = 0 := by
  obtain ⟨i, a⟩ := u
  obtain ⟨j, c⟩ := w
  change b i a ≫ projectionOfBasis k j (b j) c = 0
  by_cases h : i = j
  · subst j
    have hac : a ≠ c := fun e => hne (by rw [e])
    rw [comp_projectionOfBasis, Basis.repr_self, Finsupp.single_apply, ite_eq_right hac, zero_smul]
  · by_contra nz
    have := isIso_of_hom_simple nz
    exact h (by simpa only [SimpleClass.of_rep] using
      SimpleClass.of_eq_iff.mpr ⟨asIso (b i a ≫ projectionOfBasis k j (b j) c)⟩)

variable [Fintype (SimpleClass D)]

theorem total_basis :
    ∑ u : Σ i : SimpleClass D, Fin (n i), projectionOfBasis k u.1 (b u.1) u.2 ≫ b u.1 u.2 = 𝟙 X := by
  rw [Fintype.sum_sigma]
  simp_rw [sum_projectionOfBasis]
  apply hom_ext_from_simple k
  intro i f
  rw [Preadditive.comp_sum]
  simp [comp_simpleSupportProjector]

/-- The matrix frame attached to any basis in every simple column space.
The empty basis contributes no slots. -/
def ofSimpleBases : BlockFrame SimpleClass.rep X where
  size := Fintype.card (Σ i : SimpleClass D, Fin (n i))
  label j := ((Fintype.equivFin (Σ i : SimpleClass D, Fin (n i))).symm j).1
  ι j :=
    let u := (Fintype.equivFin (Σ i : SimpleClass D, Fin (n i))).symm j
    b u.1 u.2
  π j :=
    let u := (Fintype.equivFin (Σ i : SimpleClass D, Fin (n i))).symm j
    projectionOfBasis k u.1 (b u.1) u.2
  diag j := by
    dsimp only
    rw [comp_projectionOfBasis, Basis.repr_self, Finsupp.single_eq_same, one_smul]
  off i j h := off_basis b _ _ ((Fintype.equivFin _).symm.injective.ne h)
  total := by
    let e := Fintype.equivFin (Σ i : SimpleClass D, Fin (n i))
    exact (Equiv.sum_comp e.symm (fun u => projectionOfBasis k u.1 (b u.1) u.2 ≫ b u.1 u.2)).trans
      (total_basis b)

variable (p : PivotalStructure D) (v : AbsoluteValue k ℝ≥0)
    (r : ∀ ⦃A B : D⦄, (A ⟶ B) → ℝ≥0) (K : ℝ≥0)
    (test : ∀ {A B : D} (f : A ⟶ B), f ≠ 0 →
      ∃ g : B ⟶ A, 0 < r g ∧ r f * r g ≤ K * v (comparisonTrace k p.iso A (f ≫ g)))

include test

omit [Fintype (SimpleClass D)] in
/-- A coordinate row is norm-bounded by the duality constant times the
absolute value of its simple dimension. -/
theorem projectionOfBasis_le (i : SimpleClass D) {m : ℕ}
    (a : Basis (Fin m) k (i.rep ⟶ X))
    (ha : ∀ f, r f = Finset.univ.sup fun j => v (a.repr f j)) (j : Fin m) :
    r (projectionOfBasis k i a j) ≤ K * v (pivotalDimension k p i.rep) := by
  have hn : projectionOfBasis k i a j ≠ 0 := by
    intro h
    have he := comp_projectionOfBasis k i a (a j) j
    rw [h, comp_zero, Basis.repr_self, Finsupp.single_eq_same, one_smul] at he
    exact id_nonzero i.rep he.symm
  obtain ⟨f, hf, h⟩ := test _ hn
  rw [comparisonTrace_cyclic, comp_projectionOfBasis, map_smul, smul_eq_mul, map_mul] at h
  have tr : comparisonTrace k p.iso i.rep (𝟙 i.rep) = pivotalDimension k p i.rep := by
    change quantumDimension k (𝟙 i.rep ≫ (p.iso.app i.rep).hom) = _
    rw [Category.id_comp]
    rfl
  rw [tr, mul_comm (v (a.repr f j)), ← mul_assoc] at h
  apply le_of_mul_le_mul_right _ hf
  exact h.trans (mul_le_mul_right (CoordinateExtension.coord_le v (fun x => r x) a ha j f) _)

/-- Simultaneously choose the frames needed in `SourceFrames`. The bound
on the simple dimensions is explicit here. -/
theorem exists_bounded_of_dimension
    (orth : ∀ (X : D) (i : SimpleClass D), ∃ n, ∃ a : Basis (Fin n) k (i.rep ⟶ X),
      ∀ f, r f = Finset.univ.sup fun j => v (a.repr f j))
    (hd : ∀ i : SimpleClass D, v (pivotalDimension k p i.rep) ≤ 1) :
    ∃ frame : ∀ X : D, BlockFrame SimpleClass.rep X,
      (∀ X j, r ((frame X).ι j) ≤ 1) ∧ ∀ X j, r ((frame X).π j) ≤ K := by
  choose m a ha using orth
  refine ⟨fun X => ofSimpleBases (a X), ?_, ?_⟩
  · intro X j
    let u := (Fintype.equivFin (Σ i : SimpleClass D, Fin (m X i))).symm j
    change r (a X u.1 u.2) ≤ 1
    rw [ha]
    apply Finset.sup_le
    intro l _
    rw [Basis.repr_self_apply]
    split <;> simp
  · intro X j
    let u := (Fintype.equivFin (Σ i : SimpleClass D, Fin (m X i))).symm j
    exact (projectionOfBasis_le p v r K test u.1 (a X u.1) (ha X u.1) u.2).trans
      (mul_le_of_le_one_right bot_le (hd u.1))

/-- For nonarchimedean `v`, pivotal integrality supplies the simple
dimension bound. -/
theorem exists_bounded (hv : IsNonarchimedean v)
    (orth : ∀ (X : D) (i : SimpleClass D), ∃ n, ∃ a : Basis (Fin n) k (i.rep ⟶ X),
      ∀ f, r f = Finset.univ.sup fun j => v (a.repr f j)) :
    ∃ frame : ∀ X : D, BlockFrame SimpleClass.rep X,
      (∀ X j, r ((frame X).ι j) ≤ 1) ∧ ∀ X j, r ((frame X).π j) ≤ K := by
  apply exists_bounded_of_dimension p v r K test orth
  intro i
  let w : Valuation k ℝ≥0 := {
    toFun := v
    map_zero' := map_zero v
    map_one' := map_one v
    map_mul' := map_mul v
    map_add_le_max' := hv }
  exact (Valuation.integer.integers w).isIntegral_iff_v_le_one.mp
    ((pivotalDimension_isIntegral k p i.rep).tower_top (A := w.integer))

end CatLib.Frobenius.BlockFrame
