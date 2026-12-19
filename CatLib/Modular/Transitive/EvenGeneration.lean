/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:37:18 +08:00
-/
module

public import CatLib.Modular.Transitive.EvenMoves
public import CatLib.Modular.Transitive.SuperPrime

/-! # Generation and nonsplitting for the even fusion rules -/

@[expose] public section
noncomputable section
namespace CatLib.Transitive
open CategoryTheory MonoidalCategory FusionCenter SlTwo ClosedSimpleClasses
open scoped Classical
set_option maxHeartbeats 900000
variable {k : ℕ} {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]
local notation "L" => SimpleClass C
local notation "Iₖ" => Fin (k / 2 + 1)
local notation "Sub" => ClosedSimpleClasses ℂ C
local notation "u" => fusionUnitClass (C := C) ℂ
local notation "Z" => ClosedSimpleClasses.centralizer (⊤ : ClosedSimpleClasses ℂ C)
variable {e : Fin (k/2+1) ≃ SimpleClass C}
set_option backward.isDefEq.respectTransparency false
namespace EvenRows

theorem entry (tab : categoryTable ℂ e = evenTable k) (a b c : Iₖ) :
    fusionMultiplicity ℂ (e a).rep (e b).rep (e c).rep =
      fusionCoeff k (2*a.val) (2*b.val) (2*c.val) := by
  change categoryTable ℂ e a b c = _
  rw [tab]
  rfl

theorem generate (tab : categoryTable ℂ e = evenTable k) (unit : e 0 = u)
    {A : Sub} {i : Iₖ} (hi : e i ∈ A) (low : i ≠ 0) (high : i ≠ Fin.last _) : A = ⊤ := by
  have a : i.val ≠ 0 := fun t => low (Fin.ext t)
  have b : i.val ≠ k/2 := fun t => high (Fin.ext t)
  let j : Iₖ := ⟨1,by omega⟩
  have gen : e j ∈ A := by
    apply A.mul _ _ _ hi hi
    rw [entry tab]
    unfold fusionCoeff
    simp only [j,Nat.even_iff]
    split <;> omega
  apply top_unique
  intro l ht
  clear ht
  obtain ⟨⟨n,bound⟩,rfl⟩ := e.surjective l
  induction n with
  | zero => exact unit.symm ▸ A.unit
  | succ n ih =>
    apply A.mul _ _ _ gen (ih (by omega))
    rw [entry tab]
    unfold fusionCoeff
    simp only [j,Nat.even_iff]
    split <;> omega

theorem simple (tab : categoryTable ℂ e = evenTable k) (unit : e 0 = u) (big : 4 ≤ k)
    (cen : ∀ i, e i ∈ Z ↔ i = 0 ∨ i = Fin.last _) :
    SSimple (⊤ : Sub) := by
  constructor
  · apply lt_top_iff_ne_top.mpr
    intro eq
    let i : Iₖ := ⟨1,by omega⟩
    rcases (cen i).mp (by rw [eq];trivial) with a|a <;>
      have b := congrArg Fin.val a <;> simp [i] at b
    omega
  intro A base _
  by_cases all : A ≤ Z
  · exact .inl (le_antisymm all base)
  right
  by_contra ne
  apply all
  intro x hx
  obtain ⟨i,rfl⟩ := e.surjective x
  exact (cen i).mpr (or_iff_not_imp_left.mpr fun a => by
    by_contra b
    exact ne (generate tab unit hx a b))

theorem nonsplit (tab : categoryTable ℂ e = evenTable k) (unit : e 0 = u) (big : 4 ≤ k)
    (cen : ∀ i, e i ∈ Z ↔ i = 0 ∨ i = Fin.last _) {A : Sub} (gen : A ⊔ Z = ⊤) : A = ⊤ := by
  by_contra ne
  have le : A ≤ Z := by
    intro x hx
    obtain ⟨i,rfl⟩ := e.surjective x
    exact (cen i).mpr (or_iff_not_imp_left.mpr fun a => by
      by_contra b
      exact ne (generate tab unit hx a b))
  rw [sup_eq_right.mpr le] at gen
  exact (simple tab unit big cen).1.ne gen

end EvenRows
end CatLib.Transitive
