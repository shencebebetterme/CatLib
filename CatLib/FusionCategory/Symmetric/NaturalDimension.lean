/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:49:15 +08:00
-/
module

public import CatLib.FusionCategory.Symmetric.Deligne
public import CatLib.FusionCategory.Symmetric.ExteriorPower

/-! # Natural symmetric dimensions and the Tannakian criterion

Deligne, *Catégories tannakiennes* (1990), Theorem 7.1, p. 165, gives
three equivalent conditions. In the fusion case, the equivalence of (ii)
and (iii) follows from the trace of the alternating projector over any
algebraically closed field of characteristic zero. For the implication
to (i) over ℂ, testing simple objects suffices since
`‖dim(Xᵢ)‖ = FPdim(Xᵢ)`. Here `dim` uses the given symmetry throughout.
-/

@[expose] public section
namespace CatLib
open CategoryTheory Limits FusionCenter

/-- A symmetric fiber functor realizes `dim(X)` as the natural number
`finrank k (F.obj X)` in the ground field. -/
theorem IsTannakian.symmetricDimension_nat {k : Type*} [Field k] [NeZero (2 : k)]
    {C : Type*} [Category* C] [FusionCategory k C] [SymmetricCategory C]
    (h : IsTannakian k C) (X : C) : ∃ d : ℕ, symmetricDimension k X = d := by
  obtain ⟨F, _, hF⟩ := h
  exact ⟨Module.finrank k (F.obj X), hF.symmetricDimension_eq_finrank X⟩

section Exterior
variable (k : Type*) [Field k] [CharZero k] {C : Type*} [Category* C] [FusionCategory k C]
  [SymmetricCategory C]

/-- If `⋀ⁿ X = 0`, the zero trace of its projector forces
`dim(X) ∈ {0, …, n-1}` by the roots of the binomial polynomial. -/
theorem symmetricDimension_nat_of_isZero_exteriorPower (X : C) {n : ℕ}
    (hz : IsZero (exteriorPower k X n)) :
    ∃ d : ℕ, d < n ∧ symmetricDimension k X = d := by
  apply natCast_of_choose_eq_zero
  have h : antisymmetrizer k X n = 0 := by
    let f := antisymmetrizer k X n
    have eq : image.ι f = 0 := hz.eq_of_src _ _
    change f = 0
    rw [← image.fac f, eq, comp_zero]
  rw [← trace_antisymmetrizer, h, map_zero]

variable [IsAlgClosed k]

/-- With natural simple dimensions, the first vanishing exterior power
of an object of dimension `d` is `⋀^(d+1) X`. -/
theorem isZero_exteriorPower_iff_lt
    (pos : ∀ i : SimpleClass C, ∃ d : ℕ, symmetricDimension k i.rep = d)
    (X : C) {d : ℕ} (hd : symmetricDimension k X = d) (n : ℕ) :
    IsZero (exteriorPower k X n) ↔ d < n := by
  refine ⟨fun hz => ?_, isZero_exteriorPower_of_lt k pos X hd⟩
  obtain ⟨e, he, eq⟩ := symmetricDimension_nat_of_isZero_exteriorPower k X hz
  exact (Nat.cast_injective (R := k) (hd.symm.trans eq)).symm ▸ he

variable (C)

/-- Deligne 7.1 (ii) ↔ (iii) for fusion categories. Every symmetric dimension
is natural exactly when each object `X` has some `⋀ⁿ X = 0`. -/
theorem symmetricDimension_nat_iff_exists_isZero_exteriorPower :
    (∀ X : C, ∃ d : ℕ, symmetricDimension k X = d) ↔
      ∀ X : C, ∃ n : ℕ, 0 < n ∧ IsZero (exteriorPower k X n) := by
  constructor
  · intro pos X
    obtain ⟨d, hd⟩ := pos X
    exact ⟨d + 1, Nat.succ_pos d,
      isZero_exteriorPower_of_lt k (fun i => pos i.rep) X hd (Nat.lt_succ_self d)⟩
  · intro van X
    obtain ⟨_, _, hz⟩ := van X
    obtain ⟨d, _, hd⟩ := symmetricDimension_nat_of_isZero_exteriorPower k X hz
    exact ⟨d, hd⟩

end Exterior

variable (C : Type*) [Category* C] [FusionCategory ℂ C] [SymmetricCategory C]

/-- In a symmetric fusion category over ℂ one can test the Tannakian
criterion on the finitely many simple dimensions `dim(Xᵢ) ∈ ℕ`. -/
theorem isTannakian_iff_simple_symmetricDimension_nat :
    IsTannakian ℂ C ↔ ∀ i : SimpleClass C, ∃ d : ℕ, symmetricDimension ℂ i.rep = d := by
  refine ⟨fun h i => h.symmetricDimension_nat i.rep, fun pos => ?_⟩
  apply IsPositiveSymmetric.isTannakian
  intro i
  obtain ⟨d, hd⟩ := pos i
  rw [← norm_symmetricDimension_rep, hd, Complex.norm_natCast, Complex.ofReal_natCast]

/-- Deligne 7.1 (i) ↔ (ii) for complex fusion categories. A symmetric fiber
functor exists exactly when `dim(X) ∈ ℕ` for every object `X`. -/
theorem isTannakian_iff_symmetricDimension_nat :
    IsTannakian ℂ C ↔ ∀ X : C, ∃ d : ℕ, symmetricDimension ℂ X = d :=
  ⟨IsTannakian.symmetricDimension_nat, fun h =>
    (isTannakian_iff_simple_symmetricDimension_nat C).mpr (fun i => h i.rep)⟩

/-- Deligne 7.1 (i) ↔ (iii) for complex fusion categories. A symmetric fiber
functor exists exactly when every object has a vanishing exterior power. -/
theorem isTannakian_iff_exists_isZero_exteriorPower :
    IsTannakian ℂ C ↔ ∀ X : C, ∃ n : ℕ, 0 < n ∧ IsZero (exteriorPower ℂ X n) :=
  (isTannakian_iff_symmetricDimension_nat C).trans
    (symmetricDimension_nat_iff_exists_isZero_exteriorPower ℂ C)

end CatLib
