/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 23:15:39 +08:00
-/
module

public import CatLib.Modular.WZW.OddOrthogonal.Graph
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! # The twist test for an orthogonal diamond -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.OrthogonalDiagram
open YoungDiagram CategoryTheory MonoidalCategory FusionCenter BraidTower TensorLink
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {C : Type*} [Category.{0} C] [BraidedFusionCategory ℂ C]
local notation "L" => SimpleClass C
local notation "o" => fusionUnitClass (C:=C) ℂ
variable {n m : ℕ} {x i j k z : SimpleClass C} {a b c d : YoungDiagram}
variable {r : RibbonStructure C} {g : Graph n x} {w s : ℂ}
local notation "t" => twistScalar ℂ r

/-- In the reverse category both the root and the common multiplier
change. The multiplier cancels in each comparison of two paths. -/
structure Phases (g : Graph n x) (r : RibbonStructure C) (w s : ℂ) : Prop where
  root : IsPrimitiveRoot w (4*n)
  sign : s ≠ 0
  step : ∀ m j i u, Move n (g.shape m j).val (g.shape (m+1) i).val u →
    twistScalar ℂ r i = twistScalar ℂ r j * s * w ^ u
  square : ∀ l, Occurs (x.rep ⊗ x.rep) l → l ≠ (o) →
    ∃ d : ℤ, (d = 1 ∨ d = -1) ∧ twistScalar ℂ r l = twistScalar ℂ r x ^ 2 * w ^ d

namespace Phases

theorem nz (r : RibbonStructure C) (i : L) : twistScalar ℂ r i ≠ 0 :=
  let := SimpleClass.fintype ℂ C
  (twistScalar_isOfFinOrder ℂ r i (Vafa.simpleTwist_isOfFinOrder ℂ r i)).isUnit.ne_zero

variable (p : Phases g r w s)
include p

theorem nonzero : w ≠ 0 := p.root.ne_zero (by have := g.rank; omega)

theorem periodic {u v : ℤ} (e : w^u = w^v) : (4*(n : ℤ)) ∣ u-v := by
  have h := (p.root.zpow_eq_one_iff_dvd (u-v)).mp
    (by rw [zpow_sub₀ p.nonzero,e,div_self (zpow_ne_zero _ p.nonzero)])
  simpa using h

theorem separate (m : ℕ) (j i k : L) (a : Edge x.rep j i) (b : Edge x.rep j k)
    (e : t k = t i) : k = i := by
  obtain ⟨u,h⟩ := (g.edge m j i).mp a
  obtain ⟨v,q⟩ := (g.edge m j k).mp b
  rw [p.step _ _ _ _ h,p.step _ _ _ _ q] at e
  have z := p.periodic (mul_left_cancel₀ (mul_ne_zero (nz r j) p.sign) e)
  exact (g.shape (m+1)).injective (Subtype.ext
    (Move.separate g.rank (g.shape _ _).property (g.shape _ _).property
      (g.shape _ _).property q h z))

omit p in
theorem edge_vacuum (h : Edge (o).rep z i) : i = z := by
  let e := (Iso.refl z.rep ⊗ᵢ fusionUnitClassRepIso ℂ (C:=C)) ≪≫ (ρ_ z.rep)
  have v : Occurs z.rep i := ⟨h.some.trans e.retract⟩
  rw [occurs_iff,finrank_hom_simple_simple ℂ,← SimpleClass.of_eq_iff,SimpleClass.of_rep,
    SimpleClass.of_rep] at v
  split at v
  · assumption
  omega

theorem excludes {y f : ℕ × ℕ} (u : AddBox b a y) (v : AddBox c a f) (ha : Fits n a)
    (e : y ≠ f) (ne : i ≠ z)
    (h : Move n (g.shape m z).val (g.shape (m+1) j).val (content n f))
    (q : Move n (g.shape (m+1) j).val (g.shape (m+2) i).val (content n y)) :
    Excluded r x z i j := by
  intro l hl le eq
  obtain ⟨d,hd,dl⟩ := p.square l hl (fun a => ne (edge_vacuum (a ▸ le)))
  have eq' : w ^ content n y = w ^ (content n f + d) := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero (nz r z) (nz r j)) p.sign)
      (pow_ne_zero 2 (nz r x)))
    rw [zpow_add₀ p.nonzero]
    calc
      _ = t z * t i * t x ^ 2 := by rw [p.step _ _ _ _ q]; ring
      _ = t j ^ 2 * t l := eq
      _ = _ := by rw [dl,p.step _ _ _ _ h]; ring
  have := u.axial v ha e
  exact short (n:=n) (by omega) (by omega) (by omega) (p.periodic eq')

end Phases
end CatLib.WZW.OrthogonalDiagram
