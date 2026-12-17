/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:00:09 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.ColumnDual
public import CatLib.FusionCategory.Finiteness.DiagonalBlocks
public import CatLib.FusionCategory.Finiteness.DualModuleRank

/-! # Finiteness of indecomposable multifusion categorifications -/

@[expose] public section
noncomputable section
namespace CatLib.BlockMorita
open CategoryTheory MonoidalCategory MonoidalOpposite Limits
open scoped CatLib.SerreSubcategory
set_option backward.isDefEq.respectTransparency false
attribute [local instance] blockFusion FusionCategory.reverseTensor

universe u w
variable {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {I : Type} [Finite I]
    {R : Type*} [Ring R] {B : BasedRingData I R} {J : Type w} {C : J → Type u}
    [∀ j, Category.{0} (C j)] [∀ j, MultifusionCategory k (C j)]
    (Q : ∀ j, Categorification B k (C j)) (hc : ∀ j, IsIndecomposableMultitensorCategory (C j))

include hc in
/-- A finite family of fusion corners, followed by the finiteness of their
semisimple modules of bounded rank, gives finitely many indecomposable
multifusion categories of bounded rank. -/
theorem finite_indecomposable_of_corners {U : ∀ j, C j} [∀ j, Simple (U j)]
    (v : ∀ j, Retract (U j) (𝟙_ (C j))) {r : ℕ}
    (hr : ∀ j, Nat.card (SimpleClass (C j)) ≤ r)
    (corners : ∃ s : Finset J, ∀ j, ∃ i ∈ s, ∃ e : Block (v i) (v i) ≌ Block (v j) (v j),
      e.functor.Linear k ∧ Nonempty e.functor.Monoidal) :
    ∃ T : Finset J, ∀ j, ∃ i ∈ T, ∃ e : C i ≌ C j, e.functor.Linear k ∧ Nonempty e.functor.Monoidal := by
  classical
  obtain ⟨s, hs⟩ := corners
  choose idx mem eqv lin mon using hs
  let label (j : J) : s := ⟨idx j, mem j⟩
  apply finite_representatives_of_finite_range label (Set.toFinite _)
  intro a _
  let K := {j : J // label j = a}
  let A := Block (v a.val) (v a.val)
  let N (j : K) := Column (v j.val)
  have corner (j : K) : ∃ f : A ≌ Block (v j.val) (v j.val), f.functor.Linear k ∧ Nonempty f.functor.Monoidal := by
    have h : idx j.val = a.val := congrArg Subtype.val j.property
    let P (x : J) := ∃ f : Block (v x) (v x) ≌ Block (v j.val) (v j.val),
      f.functor.Linear k ∧ Nonempty f.functor.Monoidal
    exact Eq.mp (congrArg P h) ⟨eqv j.val, lin j.val, mon j.val⟩
  choose d dl dm using corner
  let (j : K) := dl j
  let (j : K) := (dm j).some
  choose act al compare tl tm using fun j : K => exists_dual_of_column k (v j.val) (hc j.val) (d j)
  let (j : K) : MonoidalLeftAction Aᴹᵒᵖ (N j) := act j
  let (j : K) : LinearModuleCategory Aᴹᵒᵖ (N j) k := al j
  let (j : K) := columnFinite k (v j.val)
  let (j : K) := FiniteAbelianCategory.finite_simples (k := k) (C := N j)
  have bound (j : K) : Nat.card (SimpleClass (N j)) ≤ r :=
    (column_rank_le k (v j.val)).trans (hr j.val)
  obtain ⟨T,hT⟩ := DualModuleCategory.finite_of_bounded_module_rank k (C := Aᴹᵒᵖ) (M := N)
    (fun j => column_semisimple k (v j.val)) bound
  refine ⟨T, fun j => ?_⟩
  obtain ⟨i,hi,b,bl,⟨bm⟩⟩ := hT j
  let (j : K) : (compare j).functor.Linear k := tl j
  let (j : K) : (compare j).functor.Monoidal := (tm j).some
  let := (compare j).inverseMonoidal
  let e := (compare i).trans (b.trans (compare j).symm)
  exact ⟨i,hi,e,inferInstanceAs (((compare i).functor ⋙ b.functor ⋙ (compare j).inverse).Linear k),
    ⟨inferInstanceAs (((compare i).functor ⋙ b.functor ⋙ (compare j).inverse).Monoidal)⟩⟩

include Q hc in
/-- For a fixed based ring, restricting to one column reduces finiteness to
bounded module rank and the finite list of possible diagonal fusion categories. -/
theorem finite_indecomposable_of_unit_summands {U : ∀ j, C j} [∀ j, Simple (U j)]
    (v : ∀ j, Retract (U j) (𝟙_ (C j))) :
    ∃ T : Finset J, ∀ j, ∃ i ∈ T, ∃ e : C i ≌ C j, e.functor.Linear k ∧ Nonempty e.functor.Monoidal :=
  finite_indecomposable_of_corners hc v (fun j => (Nat.card_congr (Q j).indices.symm).le)
    (finite_diagonal_blocks Q v)

include Q hc in
/-- EGNO 9.1.4, finiteness for an arbitrary nonzero indecomposable
multifusion categorification, including nonsimple tensor units. -/
private theorem finite_indecomposable_of_nonempty [Nonempty I] :
    ∃ T : Finset J, ∀ j, ∃ i ∈ T, ∃ e : C i ≌ C j, e.functor.Linear k ∧ Nonempty e.functor.Monoidal := by
  classical
  have unit (j : J) : ¬ IsZero (𝟙_ (C j)) := by
    intro z
    let i := (Q j).indices (Classical.arbitrary I)
    exact Simple.not_isZero i.rep (((tensorRight i.rep).map_isZero z).of_iso (λ_ i.rep).symm)
  have summand (j : J) : ∃ U : C j, Simple U ∧ Nonempty (Retract U (𝟙_ (C j))) := by
    obtain ⟨U, hU, f, hf⟩ := (LocallyFinite.finite_length (k := k) (𝟙_ (C j))).exists_simple_mono (unit j)
    let : Projective U := projective_of_semisimple (IsMultifusionCategory.semisimple (k := k)) U
    let : Injective U := injective_of_projective U
    exact ⟨U,hU,⟨⟨f, Injective.factorThru (𝟙 _) f, Injective.comp_factorThru ..⟩⟩⟩
  choose U hU v using summand
  exact finite_indecomposable_of_unit_summands Q hc fun j => (v j).some

omit [IsAlgClosed k] [CharZero k] in
/-- The constant functor between two zero categories is a linear tensor equivalence. -/
theorem tensorEquivalence_of_all_isZero (i j : J) (zi : ∀ X : C i, IsZero X) (zj : ∀ X : C j, IsZero X) :
    ∃ e : C i ≌ C j, e.functor.Linear k ∧ Nonempty e.functor.Monoidal := by
  let F := (Functor.const (C i)).obj (𝟙_ (C j))
  let : F.Full := ⟨fun f => ⟨0, (zj _).eq_of_src _ _⟩⟩
  let : F.Faithful := ⟨fun _ => (zi _).eq_of_src _ _⟩
  let : F.EssSurj := ⟨fun X => ⟨𝟙_ (C i), ⟨(zj _).iso (zj X)⟩⟩⟩
  let : F.IsEquivalence := {}
  let m : F.Monoidal := Functor.CoreMonoidal.toMonoidal {
    εIso := (zj _).iso (zj _)
    μIso _ _ := (zj _).iso (zj _)
    μIso_hom_natural_left := fun _ _ => (zj _).eq_of_src _ _
    μIso_hom_natural_right := fun _ _ => (zj _).eq_of_src _ _
    associativity := fun _ _ _ => (zj _).eq_of_src _ _
    left_unitality := fun _ => (zj _).eq_of_src _ _
    right_unitality := fun _ => (zj _).eq_of_src _ _ }
  exact ⟨F.asEquivalence, ⟨fun _ _ => (zj _).eq_of_src _ _⟩, ⟨m⟩⟩

include Q hc in
/-- Finiteness in EGNO 9.1.4 for indecomposable multifusion categories, even
when the based ring has no simple labels. -/
theorem finite_indecomposable :
    ∃ T : Finset J, ∀ j, ∃ i ∈ T, ∃ e : C i ≌ C j, e.functor.Linear k ∧ Nonempty e.functor.Monoidal := by
  classical
  cases isEmpty_or_nonempty I with
  | inr h => exact finite_indecomposable_of_nonempty Q hc
  | inl h =>
    have zero (j : J) (X : C j) : IsZero X := by
      by_contra nz
      obtain ⟨S, hS, _, _⟩ := (LocallyFinite.finite_length (k := k) X).exists_simple_mono nz
      exact isEmptyElim ((Q j).indices.symm (SimpleClass.of S))
    apply finite_representatives_of_finite_cover (A := Unit) (fun _ _ => True)
    · exact fun _ => ⟨(), trivial⟩
    · exact fun _ i j _ _ => tensorEquivalence_of_all_isZero i j (zero i) (zero j)

end CatLib.BlockMorita
