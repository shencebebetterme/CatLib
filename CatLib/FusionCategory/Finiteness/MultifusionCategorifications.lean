/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:13:06 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.DisconnectedBlocks
public import CatLib.FusionCategory.Finiteness.BoundedIndecomposable

/-! # Finiteness of multifusion categorifications with fixed structure constants -/

@[expose] public section
noncomputable section
namespace CatLib.BlockMorita
open CategoryTheory Limits MonoidalCategory
open scoped CatLib.AbelianProduct CatLib.SerreSubcategory
set_option backward.isDefEq.respectTransparency false
universe u w
variable (k : Type) [Field k] [IsAlgClosed k] [CharZero k]

private abbrev equivalent (A D : Type*) [Category* A] [Category* D]
    [Preadditive A] [Preadditive D] [Linear k A] [Linear k D] [MonoidalCategory A] [MonoidalCategory D] :=
  ∃ e : A ≌ D, e.functor.Linear k ∧ Nonempty e.functor.Monoidal

omit [IsAlgClosed k] [CharZero k] in
private theorem finite_products {J : Type w} (A D C : J → Type u)
    [∀ j, Category.{0} (A j)] [∀ j, Category.{0} (D j)] [∀ j, Category.{0} (C j)]
    [∀ j, MultifusionCategory k (A j)] [∀ j, MultifusionCategory k (D j)] [∀ j, MultifusionCategory k (C j)]
    (left : ∃ T : Finset J, ∀ j, ∃ i ∈ T, equivalent k (A i) (A j))
    (right : ∃ T : Finset J, ∀ j, ∃ i ∈ T, equivalent k (D i) (D j))
    (compare : ∀ j, equivalent k (A j × D j) (C j)) :
    ∃ T : Finset J, ∀ j, ∃ i ∈ T, equivalent k (C i) (C j) := by
  classical
  obtain ⟨L,hL⟩ := left
  obtain ⟨R,hR⟩ := right
  apply finite_representatives_of_finite_cover (A := L × R)
    (fun p j => equivalent k (A p.1.val × D p.2.val) (C j))
  · intro j
    obtain ⟨l,hl,f,fl,⟨fm⟩⟩ := hL j
    obtain ⟨r,hr,g,gl,⟨gm⟩⟩ := hR j
    obtain ⟨e,el,⟨em⟩⟩ := compare j
    let F := f.functor.prod g.functor
    let : F.Linear k := ⟨fun h a => Prod.hom_ext (f.functor.map_smul a h.1) (g.functor.map_smul a h.2)⟩
    exact ⟨(⟨l,hl⟩,⟨r,hr⟩), (f.prod g).trans e, inferInstanceAs ((F ⋙ e.functor).Linear k),
      ⟨inferInstanceAs (F ⋙ e.functor).Monoidal⟩⟩
  · rintro p i j ⟨e,el,⟨em⟩⟩ ⟨f,fl,⟨fm⟩⟩
    let := e.inverseMonoidal
    exact ⟨e.symm.trans f, inferInstanceAs ((e.inverse ⋙ f.functor).Linear k),
      ⟨inferInstanceAs (e.inverse ⋙ f.functor).Monoidal⟩⟩

private theorem finite_below (B : ℕ) :
    ∀ (r : ℕ) {J : Type w} (C : J → Type u) [∀ j, Category.{0} (C j)] [∀ j, MultifusionCategory k (C j)],
      (∀ j, Nat.card (SimpleClass (C j)) ≤ r) →
      (∀ j, ∀ i l t : SimpleClass (C j), fusionMultiplicity k i.rep l.rep t.rep ≤ B) →
      ∃ T : Finset J, ∀ j, ∃ i ∈ T, equivalent k (C i) (C j) := by
  classical
  intro r
  induction r with
  | zero =>
    intro J C cat mf hr hb
    apply finite_indecomposable_of_bounds k C _ hr hb
    intro j
    by_contra h
    obtain ⟨_,_,b,l,_,_⟩ := exists_smaller_blocks k h
    exact (Nat.not_lt_zero _) (l.trans_le (hr j))
  | succ r ih =>
    intro J C cat mf hr hb
    let flag (j : J) := decide (IsIndecomposableMultitensorCategory (C j))
    apply finite_representatives_of_finite_range flag (Set.toFinite _)
    intro active _
    cases active with
    | true =>
      exact finite_indecomposable_of_bounds k (fun j : {j : J // flag j = true} => C j.val)
        (fun j => of_decide_eq_true j.property) (fun j => hr j.val) (fun j => hb j.val)
    | false =>
      let L := {j : J // flag j = false}
      choose U V b small₁ small₂ t tl tm using fun j : L =>
        exists_smaller_blocks k (of_decide_eq_false j.property)
      let x (j : L) := leftUnitRetract (b j)
      let y (j : L) := rightUnitRetract (b j)
      let A (j : L) := Block (x j) (x j)
      let D (j : L) := Block (y j) (y j)
      let (j : L) := blockMultifusion k (x j)
      let (j : L) := blockMultifusion k (y j)
      have hA := ih A (fun j => Nat.le_of_lt_succ ((small₁ j).trans_le (hr j.val))) (by
        intro j i l t
        rw [diagonalMultiplicity_multifusion]
        apply hb)
      have hD := ih D (fun j => Nat.le_of_lt_succ ((small₂ j).trans_le (hr j.val))) (by
        intro j i l t
        rw [diagonalMultiplicity_multifusion]
        apply hb)
      exact finite_products k A D (fun j : L => C j.val) hA hD fun j => ⟨t j,tl j,tm j⟩

/-- A uniform bound on the rank and a uniform bound on all fusion coefficients
give finitely many linear monoidal equivalence classes of multifusion categories. -/
theorem finite_multifusion_of_bounds {J : Type w} (C : J → Type u)
    [∀ j, Category.{0} (C j)] [∀ j, MultifusionCategory k (C j)] {r B : ℕ}
    (hr : ∀ j, Nat.card (SimpleClass (C j)) ≤ r)
    (hb : ∀ j, ∀ i l t : SimpleClass (C j), fusionMultiplicity k i.rep l.rep t.rep ≤ B) :
    ∃ T : Finset J, ∀ j, ∃ i ∈ T, ∃ e : C i ≌ C j, e.functor.Linear k ∧ Nonempty e.functor.Monoidal :=
  finite_below k B r C hr hb

end CatLib.BlockMorita

namespace CatLib.Categorification
open CategoryTheory
universe u w

/-- The finiteness assertion of EGNO 9.1.4 for arbitrary multifusion categories,
including zero categories, disconnected categories, and decomposable tensor units. -/
theorem finite_multifusion_family {I k : Type} [Finite I] [Field k] [IsAlgClosed k] [CharZero k]
    {R : Type*} [Ring R] {B : BasedRingData I R} {J : Type w} {C : J → Type u}
    [∀ j, Category.{0} (C j)] [∀ j, MultifusionCategory k (C j)] (Q : ∀ j, Categorification B k (C j)) :
    ∃ T : Finset J, ∀ j, ∃ i ∈ T, ∃ e : C i ≌ C j, e.functor.Linear k ∧ Nonempty e.functor.Monoidal := by
  classical
  let := Fintype.ofFinite I
  let b := Finset.univ.sup fun p : I × I × I => (B.coeff p.1 p.2.1 p.2.2).toNat
  apply BlockMorita.finite_multifusion_of_bounds k C (r := Nat.card I) (B := b)
  · exact fun j => (Nat.card_congr (Q j).indices.symm).le
  · intro j l m n
    let q := Q j
    obtain ⟨a,rfl⟩ := q.indices.surjective l
    obtain ⟨c,rfl⟩ := q.indices.surjective m
    obtain ⟨d,rfl⟩ := q.indices.surjective n
    have eq := congrArg Int.toNat (q.coeff_eq_finrank k a c d)
    change Module.finrank k _ ≤ _
    exact (show Module.finrank k _ = (B.coeff a c d).toNat from eq.symm).le.trans <|
      Finset.le_sup (f := fun p : I × I × I => (B.coeff p.1 p.2.1 p.2.2).toNat) (Finset.mem_univ (a,c,d))

end CatLib.Categorification
