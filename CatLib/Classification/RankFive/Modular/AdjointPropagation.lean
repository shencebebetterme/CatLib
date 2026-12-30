/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 08:25:13 +08:00
-/
module

public import CatLib.Classification.RankFive.Modular.AdjointGap
public import CatLib.Classification.RankFive.Modular.AdjointNormalization
public import CatLib.Classification.RankFive.Modular.AdjointOperator
public import CatLib.FusionCategory.Braid.Tower.PathPositivity

/-! # Positive propagation on the adjoint A₂ generator graph

The two-channel crossing of the generator is unitary for *every*
choice of nondegenerate form. Five strict annular compression bounds
complete the normalization of all ten directed edges.
-/

@[expose] public section
noncomputable section
namespace CatLib.AdjointThreeFour
open CategoryTheory Category MonoidalCategory FusionCenter BraidTower
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000
set_option synthInstance.maxSize 4096

variable {C : Type*} [Category.{0} C] [BraidedFusionCategory ℂ C]
    {e : Fin 5 ≃ SimpleClass C} {D : ContravariantTensor C}
    (h : categoryTable ℂ e = rule) (r : RibbonStructure C)
local notation "X" => SimpleClass.rep (e 3)
local notation "q" => twistScalar ℂ r (e 3)
include h

include r in
/-- The dual projector is self-adjoint already before calibrating the forms. -/
theorem unitary_crossing (s : D.SimpleForms) :
    D.adj (D.tensor (s (e 3)) (s (e 3))) (D.tensor (s (e 3)) (s (e 3)))
      (β_ X X).hom = (β_ X X).inv := by
  obtain ⟨c,⟨v⟩⟩ := edge_form h s 3 4 (by decide)
  have u := Complex.norm_eq_one_of_pow_eq_one (primitive h r).pow_eq_one (by decide)
  refine twoChannel.unitary (crossing_eq h r v.toRetract) ?_ v.projector ?_ ?_
  · rw [assoc,v.retract_assoc]
  · rw [norm_pow,u,one_pow]
  · rw [show q^2 + -(q^2 + q^3) = -(q^3) by ring,norm_neg,norm_pow,u,one_pow]

private theorem pair_rank {z i : Fin 5} (paths : ∑ j, rule z 3 j * rule j 3 i = 2) :
    Module.finrank ℂ ((e i).rep ⟶ ((e z).rep ⊗ X) ⊗ X) = 2 := by
  let := Fintype.ofEquiv (Fin 5) e
  change Module.finrank ℂ ((e i).rep ⟶ (tensorRight X).obj ((e z).rep ⊗ X)) = 2
  rw [hom_finrank_map_eq_sum_simples,← e.sum_comp]
  refine Eq.trans (Finset.sum_congr rfl ?_) paths
  intro j _
  exact congrArg₂ (· * ·) (multiplicity h z j) (multiplicity h j i)

variable (pos : 0 < (twistScalar ℂ r (e 3)).re)
include pos

/-- On a two-path diamond, knowing either edge of the second path
is isometric suffices to normalize its other edge. -/
private theorem diamond (s : D.SimpleForms) (z i j k : Fin 5)
    (known : IsometricEdge e s z j) (next : IsometricEdge e s j i)
    (ne : j ≠ k) (one : rule z 3 k = 1) (two : rule k 3 i = 1)
    (paths : ∑ l, rule z 3 l * rule l 3 i = 2) (gap : StrictGap z i j) :
    IsometricEdge e s z k ↔ IsometricEdge e s k i := by
  obtain ⟨v⟩ := known
  obtain ⟨w⟩ := next
  have pos_pair {c d : ℂˣ} (m : EdgeForm e s z k c) (n : EdgeForm e s k i d) :
      ∃ t : ℝ, 0 < t ∧ (d : ℂ) * (c : ℂ) = t :=
    positive_path r (q^5) (q^2-q^3) (e.injective.ne ne) v w m n
      (pair_rank h paths) (unitary_crossing h r s) (quadratic h r)
      (compression_bound h r pos gap)
  constructor
  · rintro ⟨m⟩
    obtain ⟨d,⟨n⟩⟩ := edge_form h s k i two
    exact n.normalize (by simpa only [Units.val_one,mul_one] using pos_pair m n)
  · rintro ⟨n⟩
    obtain ⟨c,⟨m⟩⟩ := edge_form h s z k one
    exact m.normalize (by simpa only [Units.val_one,one_mul] using pos_pair m n)

/-- Right tensoring by the generator has an isometric inclusion in
each nonzero channel for a simultaneous choice of simple forms. -/
theorem isometric_edges (s₀ : D.SimpleForms) :
    ∃ s : D.SimpleForms, D.Admissible s D.one ∧
      ∀ i j, rule i 3 j = 1 → IsometricEdge e s i j := by
  obtain ⟨s,unit,u03,u11,u12,u13,u24⟩ := normalized_edges h s₀
  have u21 := (diamond h r pos s 1 1 1 2 u11 u11 (by decide) (by decide) (by decide)
    (by decide) (by decide)).mp u12
  have u32 := (diamond h r pos s 1 2 1 3 u11 u12 (by decide) (by decide) (by decide)
    (by decide) (by decide)).mp u13
  have u34 := (diamond h r pos s 1 4 2 3 u12 u24 (by decide) (by decide) (by decide)
    (by decide) (by decide)).mp u13
  have u41 := (diamond h r pos s 2 1 1 4 u21 u11 (by decide) (by decide) (by decide)
    (by decide) (by decide)).mp u24
  have u40 := (diamond h r pos s 4 3 1 0 u41 u13 (by decide) (by decide) (by decide)
    (by decide) (by decide)).mpr u03
  refine ⟨s,unit,?_⟩
  intro i j m
  fin_cases i <;> fin_cases j <;> first | assumption | exact absurd m (by decide)

end CatLib.AdjointThreeFour
