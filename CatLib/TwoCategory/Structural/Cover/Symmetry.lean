/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:18:00 +08:00
-/
module

public import CatLib.TwoCategory.Structural.Cover.Trivialization
public import CatLib.TwoCategory.Structural.Cover.Pullback
public import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-! # The identity block of a full-support cover

The action of `E × E` on `G` has one orbit when `p : E → G` is onto.
Its stabilizer at one is `E ×_G E`. The ratio of the two primitive
three-cochains is a cocycle on this fibre product and restricts to one
on the diagonal. The diagonal cosets are exactly the elements of the
kernel, even if that subgroup of the fibre product is not normal.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.Structural.Resolution
open Pointed
universe u v
variable {G : Type u} {k : Type v} [Group G] [Field k] {π : G → G → G → G → kˣ}
    (R : Resolution π)

abbrev left : R.E × R.E →* G := R.p.comp (MonoidHom.fst _ _)
abbrev right : R.E × R.E →* G := R.p.comp (MonoidHom.snd _ _)

/-- Full support gives a single orbit of the two-sided action. -/
theorem transitive (a b : G) : ∃ x, Span.target R.left R.right a x = b := by
  obtain ⟨y, hy⟩ := R.onto (a⁻¹*b)
  exact ⟨(1,y), by change (R.p 1)⁻¹ * a * R.p y = b; simp [hy]⟩

/-- The fibre product is the isotropy group of the identity. -/
def pairs : Subgroup (R.E × R.E) := R.left.eqLocus R.right

theorem mem_pairs (x : R.E × R.E) :
    x ∈ R.pairs ↔ Span.target R.left R.right 1 x = 1 := by
  change R.p x.1 = R.p x.2 ↔ (R.p x.1)⁻¹ * 1 * R.p x.2 = 1
  rw [mul_one, inv_mul_eq_one]

/-- The two pulled-back associators on pairs of lifts of the same degree. -/
def ratio (a b c : R.pairs) : kˣ :=
  R.j a.val.1 b.val.1 c.val.1 / R.j a.val.2 b.val.2 c.val.2

theorem ratio_cocycle : IsAssociatorCocycle R.ratio := by
  intro a b c d
  have h := R.boundary a.val.1 b.val.1 c.val.1 d.val.1
  have e (x : R.pairs) : R.p x.val.1 = R.p x.val.2 := x.property
  rw [e a, e b, e c, e d, R.boundary] at h
  have q := congrArg Additive.ofMul h
  apply Additive.ofMul.injective
  simp only [fourCoboundary, ratio, Subgroup.coe_mul, Prod.fst_mul, Prod.snd_mul,
    ofMul_mul, ofMul_div] at q ⊢
  linear_combination (norm := abel) q

/-- This cocycle is the vertex restriction of the two-sided groupoid weight. -/
theorem weight_eq (n : Normalized π) (a b c : R.pairs) :
    Span.weight R.left R.right π (fun x y z => R.j x.1 y.1 z.1)
      (fun x y z => R.j x.2 y.2 z.2) 1 a b c = R.ratio a b c :=
  Span.identity R.left R.right π _ _ R.pairs.subtype (fun x => x.property) n a b c

/-- The diagonal copy of the covering group. -/
def diagonal : Subgroup R.pairs :=
  ((MonoidHom.fst _ _).comp R.pairs.subtype).eqLocus ((MonoidHom.snd _ _).comp R.pairs.subtype)

def diagonalEquiv : R.E ≃* R.diagonal where
  toFun x := ⟨⟨(x,x),rfl⟩,rfl⟩
  invFun x := x.val.val.1
  left_inv _ := rfl
  right_inv x := Subtype.ext (Subtype.ext (Prod.ext rfl x.property))
  map_mul' _ _ := rfl

theorem diagonal_product :
    IsSubgroupAlgebraCochain R.ratio R.diagonal (fun _ _ => 1) := by
  intro x y z
  have e (a : R.diagonal) : a.val.val.1 = a.val.val.2 := a.property
  simp [ratio, e]

/-- Every diagonal coset has a unique representative of the form `(x,1)`. -/
def kernelCosets : R.p.ker ≃ ((↥R.pairs) ⧸ R.diagonal) := by
  let r (x : R.p.ker) : R.pairs := ⟨(x,1), x.property.trans (map_one R.p).symm⟩
  apply Equiv.ofBijective (fun x => QuotientGroup.mk (r x))
  constructor
  · intro x y h
    have e := QuotientGroup.eq.mp h
    change x.val⁻¹ * y.val = (1 : R.E)⁻¹ * 1 at e
    rw [inv_mul_cancel, inv_mul_eq_one] at e
    exact Subtype.ext e
  · intro c
    induction c using QuotientGroup.induction_on with
    | _ a =>
      have h : R.p a.val.1 = R.p a.val.2 := a.property
      let x : R.p.ker := ⟨a.val.1 * a.val.2⁻¹, by
        change R.p (a.val.1 * a.val.2⁻¹) = 1
        rw [map_mul, map_inv, h, mul_inv_cancel]⟩
      refine ⟨x, QuotientGroup.eq.mpr ?_⟩
      change (a.val.1 * a.val.2⁻¹)⁻¹ * a.val.1 = (1 : R.E)⁻¹ * a.val.2
      simp [mul_assoc]

end CatLib.TwoCategory.Structural.Resolution
