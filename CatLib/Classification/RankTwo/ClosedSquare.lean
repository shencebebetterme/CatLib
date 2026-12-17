/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 20:42:06 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankTwo.MainTheorem
public import CatLib.FusionCategory.ClosedSimpleClasses
public import CatLib.FusionCategory.Grothendieck.NumberedFusionTable
public import CatLib.FusionCategory.Grothendieck.SimpleMultiplicity

/-! # Rank-two fusion rules inside a fusion category of arbitrary rank -/
@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
open scoped Classical Matrix
namespace CatLib.RankTwo

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  {n : ℕ} (e : Fin n ≃ SimpleClass C) {u j : Fin n}

/-- When the square of a nonunit simple is supported on the unit and itself
and contains the unit, its self-multiplicity is at most one. -/
theorem closed_square_multiplicity_le_one (hu : e u = fusionUnitClass ℂ) (hj : j ≠ u)
    (unit : categoryTable ℂ e j j u = 1)
    (closed : ∀ l, l ≠ u → l ≠ j → categoryTable ℂ e j j l = 0) :
    categoryTable ℂ e j j j ≤ 1 := by
  classical
  let t := categoryTable ℂ e
  let d i := e.symm (fusionDualClass ℂ (e i))
  have laws : t.Laws u d := by simpa [t,d,←hu] using categoryTable_laws ℂ e
  have fixed (i : Fin n) (one : t i i u = 1) : fusionDualClass ℂ (e i) = e i := by
    have p := laws.coeff_unit i i
    have eq : d i=i := by by_contra hn; simp [one,hn] at p
    simpa [d] using congrArg e eq
  let s (i : SimpleClass C) := i=e u ∨ i=e j
  have mult (a b l : SimpleClass C) (ha : s a) (hb : s b)
      (nz : fusionMultiplicity ℂ a.rep b.rep l.rep ≠ 0) : s l := by
    obtain ⟨k,rfl⟩ := e.surjective l
    by_contra hn
    have ku : k ≠ u := fun h => hn (Or.inl (congrArg e h))
    have kj : k ≠ j := fun h => hn (Or.inr (congrArg e h))
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · exact nz (by change t u u k=0; simp [laws.leftUnit,ku.symm])
    · exact nz (by change t u j k=0; simp [laws.leftUnit,kj.symm])
    · exact nz (by change t j u k=0; simp [laws.rightUnit,kj.symm])
    · exact nz (closed k ku kj)
  let S : ClosedSimpleClasses ℂ C := {
    mem := s
    unit := Or.inl hu.symm
    dual := by
      rintro a (rfl|rfl)
      · exact Or.inl (fixed u (by simp [laws.leftUnit]))
      · exact Or.inr (fixed j unit)
    mul := mult }
  let := Fintype.ofEquiv {i // S.mem i} S.simpleEquiv.symm
  let A : Fin 2 → {i : SimpleClass C // S.mem i} :=
    ![⟨e u,Or.inl rfl⟩,⟨e j,Or.inr rfl⟩]
  have bij : Function.Bijective A := by
    constructor
    · intro i l h
      have h' := congrArg Subtype.val h
      fin_cases i <;> fin_cases l <;> first | rfl | exact (hj (e.injective h')).elim | exact (hj (e.injective h'.symm)).elim
    · rintro ⟨i, hi⟩
      rcases hi with rfl|rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
  have rank : Fintype.card (SimpleClass S.Category)=2 := by
    simpa using Fintype.card_congr (S.simpleEquiv.trans (Equiv.ofBijective A bij).symm)
  let := S.fusionCategory
  obtain ⟨P⟩ := nonempty_presentation ℂ S.Category rank
  have val : (S.simpleEquiv P.x).1 = e j := by
    rcases (S.simpleEquiv P.x).property with h|h
    · exact (P.ne_unit (S.simpleEquiv.injective (Subtype.ext (h.trans (hu.trans S.unit_label.symm))))).elim
    · exact h
  have m := S.multiplicity P.x P.x P.x
  rw [val] at m
  change Module.finrank ℂ (P.x.rep ⟶ P.x.rep ⊗ P.x.rep) = t j j j at m
  rw [P.nonunit_multiplicity] at m
  change t j j j ≤ 1
  rw [←m]
  exact P.coefficient_le_one rank

/-- A simple whose square is the unit is its own tensor inverse. -/
theorem tensorInvertible_of_square_unit (hu : e u = fusionUnitClass ℂ)
    (square : ∀ k, categoryTable ℂ e j j k = if k=u then 1 else 0) :
    IsTensorInvertible (e j).rep := by
  obtain ⟨t⟩ := iso_of_simple_multiplicities ℂ ((e j).rep ⊗ (e j).rep) (e u) (by
    intro i
    obtain ⟨l,rfl⟩ := e.surjective i
    simpa only [categoryTable,fusionMultiplicity,e.apply_eq_iff_eq] using square l)
  let q := t ≪≫ eqToIso (congrArg SimpleClass.rep hu) ≪≫ fusionUnitClassRepIso ℂ
  exact ⟨(e j).rep,⟨q⟩,⟨q⟩⟩

/-- A noninvertible simple with a closed square has the Fibonacci rule. -/
theorem closed_square_multiplicity_eq_one (hu : e u = fusionUnitClass ℂ) (hj : j ≠ u)
    (noninv : ¬IsTensorInvertible (e j).rep) (unit : categoryTable ℂ e j j u = 1)
    (closed : ∀ l, l ≠ u → l ≠ j → categoryTable ℂ e j j l = 0) :
    categoryTable ℂ e j j j = 1 := by
  have b := closed_square_multiplicity_le_one e hu hj unit closed
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp b with zero|one
  · apply (noninv (tensorInvertible_of_square_unit e hu ?_)).elim
    intro l
    by_cases lu : l=u
    · simpa [lu] using unit
    by_cases lj : l=j
    · simpa [lj,hj] using zero
    · simpa [lu] using closed l lu lj
  · exact one

end CatLib.RankTwo
