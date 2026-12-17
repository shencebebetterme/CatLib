/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 22:21:04 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SubquotientBasis
public import CatLib.FusionCategory.Dimension.RegularHom
public import CatLib.FusionCategory.Dimension.ModuleCategory
public import CatLib.CategoryTheory.Semisimple.Closure

/-! # The endpoint data for a nonzero pair of outer subquotients

Use the actual simple multiplicities and Frobenius–Perron weights. The
two bases live on the same spaces and come from the induced norms in
Lemma 7.1. This construction is independent of the refinement argument.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.WordCoordinates
open CategoryTheory MonoidalCategory Module ScalarLift Limits
open scoped NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    {P B : C} (q : P ⟶ B) [Epi q] (hn : 𝟙 B ≠ 0) (n : ℕ)

local notation "Xn" => actionWord (P ⊗ (Pᘁ : C)) (𝟙_ C) n
local notation "Yn" => actionWord (𝟙_ C) (𝟙_ C) n
local notation "ιn" => repeatMap (embed q) n
local notation "ℓn" => repeatMap (ScalarLift.scalar q) n

omit [IsAlgClosed k] in
include hn in
theorem middle_splits : IsSplitMono ιn ∧ IsSplitEpi ℓn := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  let : IsSplitEpi q := ((IsMultifusionCategory.semisimple (k := k) P).quotient
    q (LocallyFinite.finite_length (k := k) B)).2
  let : Mono (embed q) := ScalarLift.mono q hn
  let := FusionCategory.projective k (T q)
  let := injective_of_projective (T q)
  let : IsSplitMono (embed q) := IsSplitMono.mk' ⟨Injective.factorThru (𝟙 _) _, Injective.comp_factorThru ..⟩
  let : IsSplitEpi (ScalarLift.scalar q) := ScalarLift.split q
  exact ⟨IsSplitMono.mk' ⟨_, repeatMap_retraction _ _ (IsSplitMono.id (embed q)) n⟩,
    IsSplitEpi.mk' ⟨_, repeatMap_retraction _ _ (IsSplitEpi.id (ScalarLift.scalar q)) n⟩⟩

variable [Fintype (SimpleClass C)] {Word : C → Prop} {s : WordMoves Word}
    {p : PivotalStructure C} {w : AbsoluteValue k ℝ≥0} (t : WordCoordinates s p w)
    (hc : HasSphericalCompleteness w) (hr : Function.Surjective w)
    (hp : Word P) (D : SimpleClass C → C) (hd : ∀ j, Word (D j))
    (u : ∀ j, D j ⟶ j.rep) [∀ j, Epi (u j)]
    (o : Outer Word) [IsSplitMono o.u] [IsSplitMono o.v] [IsSplitEpi o.a] [IsSplitEpi o.b]
    (nz : ¬ IsZero (o.L ⊗ (actionWord (𝟙_ C) (𝟙_ C) n ⊗ o.R)))

/-- Exactness in both directions identifies the determinant norms uniquely.
The inequalities in the other directions are inherited from `Endpoints`. -/
structure ExactEndpoints extends t.Endpoints q n D u where
  target_attain : ∀ (j : SimpleClass C) (x : j.rep ⟶ o.L ⊗ (Yn ⊗ o.R)),
    ∃ z, z ≫ o.quot Yn = x ∧ t.norm.size (u j ≫ z ≫ o.incl Yn) ≤ coordSupNorm (realAbv w) (target j) x
  source_bound : ∀ (j : SimpleClass C) (a : j.rep ⟶ o.L ⊗ (actionWord (T q) (𝟙_ C) n ⊗ o.R))
    (z : j.rep ⟶ o.S ⊗ (Xn ⊗ o.T)), z ≫ o.quot Xn = a ≫ o.L ◁ (ιn ▷ o.R) →
      coordSupNorm (realAbv w) (source j) (a ≫ o.L ◁ (ℓn ▷ o.R)) ≤ t.norm.size (u j ≫ z ≫ o.incl Xn)

/-- The existence of the endpoint norms does not have to be assumed
in the two-filtration estimate. The fixed determinant basis is arbitrary. -/
def endpointsOfOuter : ExactEndpoints q n t D u := by
  let : IsSplitMono ιn := (middle_splits q hn n).1
  let : IsSplitEpi ℓn := (middle_splits q hn n).2
  have hx : Word Xn := actionWord_mem s (s.tensor hp (s.dual hp)) s.unit n
  have hy : Word Yn := actionWord_mem s s.unit s.unit n
  let bottom := fun j ↦ bottom_basis hc hr t o (hd j) (u j) hy
  let top := fun j ↦ top_basis hc hr t o (hd j) (u j) hx ιn ℓn
  refine { o := o
           rank := fun j ↦ finrank k (j.rep ⟶ o.L ⊗ (Yn ⊗ o.R))
           weight := fun j ↦ fusionFPDim k j.rep
           nonneg := fun j ↦ (fusionFPDim_rep_pos k j).le
           pos := ?_
           target := fun j ↦ (bottom j).choose
           source := fun j ↦ (top j).choose
           fixed := fun j ↦ finBasis k _
           restrict := fun j ↦ (bottom j).choose_spec.1
           attain := fun j ↦ (top j).choose_spec.2
           target_attain := fun j ↦ (bottom j).choose_spec.2
           source_bound := fun j ↦ (top j).choose_spec.1 }
  have h := fusionFPDim_pos_of_nonzero k _ nz
  rw [fusionFPDim_sum_simples k] at h
  rw [Finset.sum_congr rfl (fun i _ ↦ mul_comm _ (fusionFPDim k i.rep))] at h
  exact h

end CatLib.Frobenius.WordCoordinates
