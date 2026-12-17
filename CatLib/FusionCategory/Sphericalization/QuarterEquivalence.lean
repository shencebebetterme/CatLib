/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 23:12:57 +08:00
-/
module

public import CatLib.FusionCategory.Sphericalization.QuarterCover

/-! # The underlying category of the order-four cover

A fourth root `q` of the identity determines two commuting involutions.
The first is `s = q²`. Take the polynomial square root `r(s)` acting by
`1` and `i` on the two signs of `s`, and set `t = q · r(s)⁻¹`. Conversely
`q = t · r(s)`. This identifies the underlying category with an iterated
sphericalization. The tensor product on the order-four cover uses the
pivotal pairs themselves.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuarterCover

open CategoryTheory MonoidalCategory
open Complex (I)
open BalancedCover (comparison)
open scoped CatLib.BalancedCover.Cover
set_option backward.isDefEq.respectTransparency false

section Signs

variable {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] {X Y : C}

/-- The polynomial `(1+i)/2 + (1-i)/2 · s` squares to any involution `s`. -/
def signRoot (s : X ⟶ X) : X ⟶ X :=
  ((1 + I) / 2) • 𝟙 X + ((1 - I) / 2) • s

theorem signRoot_sq {s : X ⟶ X} (hs : s ≫ s = 𝟙 X) :
    signRoot s ≫ signRoot s = s := by
  let a := (1 + I) / 2
  let b := (1 - I) / 2
  have h₁ : a * a + b * b = 0 := by dsimp [a, b]; ring_nf; simp [Complex.I_sq]
  have h₂ : a * b + b * a = 1 := by dsimp [a, b]; ring_nf; simp [Complex.I_sq]; ring
  change (a • 𝟙 X + b • s) ≫ (a • 𝟙 X + b • s) = s
  simp only [Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp,
    Linear.comp_smul, Category.id_comp, Category.comp_id, hs]
  calc
    _ = (a * a + b * b) • 𝟙 X + (a * b + b * a) • s := by module
    _ = _ := by rw [h₁, h₂, zero_smul, one_smul, zero_add]

theorem signRoot_natural {s : X ⟶ X} {r : Y ⟶ Y} {f : X ⟶ Y}
    (h : f ≫ r = s ≫ f) : f ≫ signRoot r = signRoot s ≫ f := by
  simp only [signRoot, Preadditive.add_comp, Preadditive.comp_add, Linear.smul_comp,
    Linear.comp_smul, Category.id_comp, Category.comp_id, h]

omit [Preadditive C] [Linear ℂ C] in
private theorem square_comp {s t : X ⟶ X} (h : t ≫ s = s ≫ t) :
    (t ≫ s) ≫ (t ≫ s) = (t ≫ t) ≫ (s ≫ s) := by
  rw [Category.assoc, ← Category.assoc s, ← h, Category.assoc, Category.assoc]

private theorem phase_of_signs_sq {s t : X ⟶ X} (hs : s ≫ s = 𝟙 X) (ht : t ≫ t = 𝟙 X)
    (h : t ≫ s = s ≫ t) : (t ≫ signRoot s) ≫ (t ≫ signRoot s) = s := by
  rw [square_comp (signRoot_natural h), ht, Category.id_comp, signRoot_sq hs]

omit [Preadditive C] [Linear ℂ C] in
private theorem intertwine_sq {q : X ⟶ X} {r : Y ⟶ Y} {f : X ⟶ Y}
    (h : f ≫ r = q ≫ f) : f ≫ (r ≫ r) = (q ≫ q) ≫ f := by
  rw [← Category.assoc, h, Category.assoc, h, Category.assoc]

private theorem decompose {q : X ⟶ X} (hq : (q ≫ q) ≫ (q ≫ q) = 𝟙 X) :
    ∃ s t : X ⟶ X, s ≫ s = 𝟙 X ∧ t ≫ t = 𝟙 X ∧ t ≫ s = s ≫ t ∧ t ≫ signRoot s = q := by
  let s := q ≫ q
  let u := signRoot s
  have hs : s ≫ s = 𝟙 X := hq
  have hu : u ≫ u = s := signRoot_sq hs
  have hq' : q ≫ s = s ≫ q := (Category.assoc q q q).symm
  have us : u ≫ s = s ≫ u := (signRoot_natural (show s ≫ s = s ≫ s from rfl)).symm
  have uq : q ≫ u = u ≫ q := signRoot_natural hq'
  have qs : (q ≫ u) ≫ s = s ≫ (q ≫ u) := by
    rw [Category.assoc, us, ← Category.assoc, hq', Category.assoc]
  refine ⟨s, (q ≫ u) ≫ s, hs, ?_, ?_, ?_⟩
  · rw [square_comp qs, square_comp uq, hu, hs, Category.comp_id]
  · rw [Category.assoc, hs, Category.comp_id, ← Category.assoc s, ← qs, Category.assoc,
      hs, Category.comp_id]
  · change ((q ≫ u) ≫ s) ≫ u = q
    rw [Category.assoc, ← us, ← Category.assoc, Category.assoc q, hu, Category.assoc, hs,
      Category.comp_id]

end Signs

variable (C : Type*) [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
  [Fintype (SimpleClass (BalancedCover.Cover C))]

local notation "J" => comparison (C := C)
local notation "K" => comparison (C := BalancedCover.Cover C)
local notation "D" => BalancedCover.Cover (BalancedCover.Cover C)

variable {C}

namespace Coordinates

def first (A : D) : A.obj.obj ⟶ A.obj.obj := SphericalCover.involution J A.obj
def second (A : D) : A.obj.obj ⟶ A.obj.obj := (SphericalCover.involution K A).1

private theorem first_sq (A : D) : first A ≫ first A = 𝟙 _ :=
  SphericalCover.involution_sq J A.obj

private theorem second_sq (A : D) : second A ≫ second A = 𝟙 _ :=
  congrArg Subtype.val (SphericalCover.involution_sq K A)

private theorem commute (A : D) : second A ≫ first A = first A ≫ second A :=
  (SphericalCover.hom_iff J _).mp (SphericalCover.involution K A).2

def combine (A : D) : A.obj.obj ⟶ A.obj.obj := second A ≫ signRoot (first A)

private theorem combine_sq (A : D) : combine A ≫ combine A = first A :=
  phase_of_signs_sq (first_sq A) (second_sq A) (commute A)

def combineObj (A : D) : Cover C :=
  ofPhase A.obj.obj (combine A) (by rw [combine_sq, first_sq])

private theorem combine_commute {A B : D} (f : A.obj.obj ⟶ B.obj.obj) :
    f ≫ combine B = combine A ≫ f ↔
      f ≫ first B = first A ≫ f ∧ f ≫ second B = second A ≫ f := by
  constructor
  · intro h
    have g := intertwine_sq h
    rw [combine_sq, combine_sq] at g
    refine ⟨g, ?_⟩
    let r := signRoot (first B)
    have cancel (u : A.obj.obj ⟶ B.obj.obj) : (u ≫ r) ≫ r ≫ first B = u := by
      rw [Category.assoc, ← Category.assoc r, signRoot_sq (first_sq B), first_sq, Category.comp_id]
    rw [← cancel (f ≫ second B), ← cancel (second A ≫ f)]
    congr 1
    rw [Category.assoc, Category.assoc (second A) f, signRoot_natural g,
      ← Category.assoc (second A)]
    exact h
  · rintro ⟨g, h⟩
    rw [combine, combine, ← Category.assoc, h, Category.assoc, signRoot_natural g, Category.assoc]

end Coordinates
open Coordinates

variable (C)

/-- Combine the two signs into a single phase without changing the underlying maps. -/
def combineFunctor : D ⥤ Cover C where
  obj := combineObj
  map {A B} f := ⟨f.1.1, (hom_iff (A := combineObj A) (B := combineObj B) _).mpr (by
    simp only [combineObj, ofPhase_phase]
    apply (combine_commute (A := A) (B := B) _).mpr
    exact ⟨(SphericalCover.hom_iff J _).mp f.1.2,
      congrArg Subtype.val ((SphericalCover.hom_iff K _).mp f.2)⟩)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (combineFunctor C).Faithful where
  map_injective h := by
    have e := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext e)

instance : (combineFunctor C).Full where
  map_surjective {A B} f := by
    have h := (hom_iff (A := combineObj A) (B := combineObj B) _).mp f.2
    simp only [combineObj, ofPhase_phase] at h
    obtain ⟨hs, ht⟩ := (combine_commute (A := A) (B := B) _).mp h
    let g : A.obj ⟶ B.obj := ⟨f.1, (SphericalCover.hom_iff J _).mpr hs⟩
    exact ⟨⟨g, (SphericalCover.hom_iff K _).mpr (Subtype.ext ht)⟩, Subtype.ext rfl⟩

instance : (combineFunctor C).EssSurj where
  mem_essImage X := by
    obtain ⟨s, t, hs, ht, h, e⟩ := decompose X.order
    let A := SphericalCover.ofInvolution J X.obj s hs
    let u : A ⟶ A := ⟨t, (SphericalCover.hom_iff J (X := A) (Y := A) _).mpr (by
      simpa only [A, SphericalCover.ofInvolution_involution] using h)⟩
    let B := SphericalCover.ofInvolution K A u (Subtype.ext ht)
    have one : first B = s := SphericalCover.ofInvolution_involution ..
    have two : second B = t := congrArg Subtype.val
      (SphericalCover.ofInvolution_involution K A u (Subtype.ext ht))
    refine ⟨B, ⟨isoMk (A := combineObj B) (B := X) (Iso.refl X.obj) ((hom_iff _).mpr ?_)⟩⟩
    have hB : phase (combineObj B).lift = combine B :=
      ofPhase_phase _ _ _
    have eq : combine B = phase X.lift := by
      change second B ≫ signRoot (first B) = _
      rw [two, one]
      exact e
    exact (Category.id_comp (phase X.lift)).trans
      ((hB.trans eq).symm.trans (Category.comp_id (phase (combineObj B).lift)).symm)

/-- The additive category is equivalent to the iterated sphericalization. -/
def equivalence : D ≌ Cover C := by
  letI : (combineFunctor C).IsEquivalence := {}
  exact (combineFunctor C).asEquivalence

end CatLib.QuarterCover
