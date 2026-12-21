/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 11:57:54 +08:00
-/
module

public import CatLib.GroupTheory.Naidu.ScalarProduct
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.CharZero.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Tactic.NormNum

/-! # Failure of the displayed product in Gelaki–Naidu, Theorem 5.2

Use a split extension of C₂ by C₂, a coboundary, and trivial ψ.
The section is multiplicative. All its stabilizer multipliers are trivial.
-/

@[expose] public section
namespace CatLib.GelakiNaidu.Klein
open Multiplicative Subgroup
abbrev Two := Multiplicative (ZMod 2)
abbrev G := Two × Two
def H := (MonoidHom.fst Two Two).ker
def h : H := ⟨(1,ofAdd 1),rfl⟩
def x : normalizer (H : Set G) :=
  ⟨(ofAdd 1,1),mem_normalizer_iff'.mpr fun t => by rw [mul_comm]⟩

theorem square : x * x = 1 := Subtype.ext (by decide)
theorem outside : x.val ∉ H := by
  change (ofAdd (1 : ZMod 2)) ≠ 1
  decide

theorem cases (t : H) : t = 1 ∨ t = h := by
  obtain ⟨⟨a,b⟩,w⟩ := t
  change a = 1 at w
  subst a
  fin_cases b
  · left; rfl
  · right; rfl

variable {A : Type*} [CommGroup A] (r : A)

def gauge (a b : G) := if a = x.val ∧ b = h.val then r else 1
def ω := associatorCoboundary (gauge r)
def ψ : H → H → A := fun _ _ => 1

theorem normalized : IsNormalizedAssociator (ω r) := by
  constructor <;> intro a b <;>
    simp [ω,associatorCoboundary,gauge,show (1 : G) ≠ x.val by decide,
      show (1 : G) ≠ h.val by decide]

theorem cocycle : IsAssociatorCocycle (ω r) := associatorCoboundary_isCocycle _

theorem subgroup : IsSubgroupAlgebraCochain (ω r) H ψ := by
  have eq (a : H) : a.val ≠ x.val := fun w => outside (w ▸ a.property)
  intro a b c
  simp [ψ,ω,associatorCoboundary,gauge,eq,show a.val*b.val ≠ x.val from eq (a*b)]

theorem multipliers (g : normalizer (H : Set G)) (hg : g = 1 ∨ g = x) :
    Trivializes (ω r) ψ g 1 := by
  intro a b
  rcases hg with rfl|rfl <;> rcases cases a with rfl|rfl <;> rcases cases b with rfl|rfl <;>
    simp +decide [multiplier,multiplierValue,ω,associatorCoboundary,gauge,ψ]

theorem beta_unit : printedBeta (ω r) ψ 1 1 1 = 1 := by
  funext a
  rcases cases a with rfl|rfl <;>
    simp +decide [printedBeta,ω,associatorCoboundary,gauge,ψ]

theorem beta_value : printedBeta (ω r) ψ x x 1 h = r⁻¹ := by
  simp +decide [printedBeta,ω,associatorCoboundary,gauge,ψ]

theorem not_compatible (hr : r*r ≠ 1) :
    ¬ Compatible (ω r) ψ x x 1 (printedBeta (ω r) ψ x x 1) := by
  intro c
  have w := (compatible_iff_character _ _ _ _ _ _ _ _ _
    (multipliers r x (.inr rfl)) (multipliers r x (.inr rfl)) (multipliers r 1 (.inl rfl))).mp c h h
  have u : printedBeta (ω r) ψ x x 1 1 = 1 := by
    simp +decide [printedBeta,ω,associatorCoboundary,gauge,ψ]
  simp only [factor,Pi.one_apply,one_mul,div_one,show h*h = 1 from Subtype.ext (by decide),
    u,beta_value,← mul_inv_rev] at w
  exact hr (inv_eq_one.mp w.symm)

/-- Failure of (6) and (7) over every characteristic-zero field.
The identity trivialization also satisfies the prescription after (6). -/
theorem printed_product_fails (k : Type*) [Field k] [CharZero k] :
    ∃ w : G → G → G → kˣ, IsNormalizedAssociator w ∧ IsAssociatorCocycle w ∧
      IsSubgroupAlgebraCochain (fun a b c => (w a b c)⁻¹) H ψ ∧
      printedBeta w ψ 1 1 1 = 1 ∧ Trivializes w ψ 1 1 ∧ Trivializes w ψ x 1 ∧
      x*x = 1 ∧ x.val ∉ H ∧ ¬ Compatible w ψ x x 1 (printedBeta w ψ x x 1) ∧
      ¬ ∃ χ : H →* kˣ, ∀ a, χ a = factor x (printedBeta w ψ x x 1) 1 1 1 a := by
  let s : kˣ := Units.mk0 2 (by norm_num)
  have n := not_compatible s (by
    intro e
    have z : (2:k) * 2 = 1 := congrArg Units.val e
    norm_num at z)
  have i := multipliers s 1 (.inl rfl)
  have j := multipliers s x (.inr rfl)
  refine ⟨ω s,normalized s,cocycle s,?_,beta_unit s,i,j,square,outside,n,?_⟩
  · intro a b c
    simpa [ψ] using (subgroup s a b c).symm
  · rintro ⟨χ,e⟩
    apply n
    apply (compatible_iff_character _ _ _ _ _ _ _ _ _ j j i).mpr
    intro a b
    rw [← e,← e,← e,map_mul]

end CatLib.GelakiNaidu.Klein
