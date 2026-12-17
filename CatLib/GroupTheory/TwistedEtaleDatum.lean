/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 15:16:59 +08:00
-/
module

public import CatLib.GroupTheory.AssociatorTransgression
public import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

/-! # Equivariant twisted subgroup algebras

Davydov and Simmons, *On Lagrangian algebras in group-theoretical braided
fusion categories*, Proposition 2.15 and Theorem 2.19. We use the rightward
associator ω = α⁻¹ and right transports r_x(e_a) = R(x,a)e_{x⁻¹ax}.
Their ε_x(f) is the coefficient of the inverse transport at f.
The coefficient group can be the circle or the units of a field.
-/

@[expose] public section
namespace CatLib
variable {G A : Type*} [Group G] [CommGroup A]

/-- The data (H,F,γ,ε) in right-transport convention. The three scalar
conditions encode projectivity, compatibility with multiplication and
braided commutativity, respectively. -/
structure TwistedEtaleDatum (ω : G → G → G → A) where
  /-- H stabilizes a chosen primitive idempotent in degree 1. -/
  H : Subgroup G
  /-- F is the support of the chosen block. -/
  F : Subgroup G
  /-- Every flux of the block lies in H. -/
  le : F ≤ H
  /-- Conjugation by H preserves F. -/
  normal : ∀ (x : H) (a : F), x.val * a.val * x.val⁻¹ ∈ F
  /-- The product e_a e_b = γ(a,b)e_{ab}. -/
  γ : F → F → A
  /-- Twisted associativity, equivalently dγ = (ω|F)⁻¹. -/
  assoc : IsSubgroupAlgebraCochain ω F γ
  /-- The transport coefficient r_x(e_a) = R(x,a)e_{x⁻¹ax}. -/
  R : H → F → A
  /-- r_y r_x = θ_a(x,y) r_{xy} on degree a. -/
  action : ∀ (x y : H) (a b : F), a.val*x.val = x.val*b.val →
    R x a * R y b = doubleTheta ω a x y * R (x*y) a
  /-- r_x(e_a e_b) = Γ_x(a,b) r_x(e_a) r_x(e_b). -/
  product : ∀ (x : H) (a b c d : F), a.val*x.val = x.val*c.val → b.val*x.val = x.val*d.val →
    γ a b * R x (a*b) = conjugationCochain ω x a b * (R x a * R x b * γ c d)
  /-- e_a e_b = e_b r_b(e_a), the commutativity law in the center. -/
  comm : ∀ (a b c : F), a*b = b*c → γ a b = R (Subgroup.inclusion le b) a * γ b c

namespace TwistedEtaleDatum
variable {ω : G → G → G → A} (P : TwistedEtaleDatum ω)

/-- F as a normal subgroup of H, for the quotient H/F. -/
instance normal_subgroupOf : (P.F.subgroupOf P.H).Normal where
  conj_mem a ha x := P.normal x ⟨a.val,ha⟩

/-- In left-action notation, x · e_f = ε_x(f) e_{xfx⁻¹}. -/
def ε (x : P.H) (f : P.F) : A :=
  (P.R x ⟨x.val * f.val * x.val⁻¹,P.normal x f⟩)⁻¹

/-- On F × F, ε_f(g) = γ(f,g)/γ(fgf⁻¹,f). In particular, for F = H
the entire equivariant structure is forced by the multiplication. -/
theorem epsilon_on_F (f g : P.F) :
    P.ε (Subgroup.inclusion P.le f) g = P.γ f g / P.γ (f*g*f⁻¹) f := by
  change (P.R (Subgroup.inclusion P.le f) (f*g*f⁻¹))⁻¹ = _
  rw [P.comm (f*g*f⁻¹) f g (by rw [inv_mul_cancel_right])]
  simp

/-- The unique possible right transport on the support is
R(x,a) = γ(a,x)/γ(x,x⁻¹ax). -/
theorem transport_on_F (x a : P.F) :
    P.R (Subgroup.inclusion P.le x) a = P.γ a x / P.γ x (rightConjugation x a) := by
  rw [P.comm a x (rightConjugation x a) (by simp [rightConjugation, ← mul_assoc])]
  simp

theorem transport_one (n : IsNormalizedAssociator ω) (a : P.F) : P.R 1 a = 1 := by
  have e := P.action 1 1 a a (by simp)
  simp only [one_mul, OneMemClass.coe_one, doubleTheta, n.middle,n.left,
    one_div, inv_one] at e
  exact mul_right_cancel (e.trans (one_mul _).symm)

theorem transport_unit (n : IsNormalizedAssociator ω) (x : P.H) : P.R x 1 = 1 := by
  have e := P.product x 1 1 1 1 (by simp) (by simp)
  simp only [one_mul, OneMemClass.coe_one, conjugationCochain, map_one, n.left, n.middle,
    one_div, inv_one] at e
  rw [mul_comm (P.γ 1 1)] at e
  exact mul_left_cancel ((mul_right_cancel e).symm.trans (mul_one _).symm)

end TwistedEtaleDatum

namespace IsSubgroupAlgebraCochain
variable {ω : G → G → G → A} {H : Subgroup G} {γ : H → H → A}
    (hγ : IsSubgroupAlgebraCochain ω H γ)

private abbrev value (γ : H → H → A) (a b : H) := Additive.ofMul (γ a b)
private abbrev weight (ω : G → G → G → A) (a b c : H) := Additive.ofMul (ω a b c)
local notation "v" => value γ
local notation "w" => weight (H := H) ω

include hγ in
private theorem defect (a b c : H) :
    v a b + v (a*b) c - (v b c + v a (b*c)) = w a b c :=
  sub_eq_iff_eq_add.mpr (hγ a b c)

private theorem move (x a : H) : x * rightConjugation x a = a*x := by
  simp [rightConjugation, ← mul_assoc]

include hγ in
/-- Conjugation by homogeneous units acts projectively with multiplier θ. -/
theorem inner_action (x y a : H) :
    γ a x / γ x (rightConjugation x a) *
      (γ (rightConjugation x a) y / γ y (rightConjugation (x*y) a)) =
    doubleTheta ω a x y * (γ a (x*y) / γ (x*y) (rightConjugation (x*y) a)) := by
  let b := rightConjugation x a
  let c := rightConjugation (x*y) a
  have hc : y*c = b*y := by
    have e : c = rightConjugation y b := by simp [b,c,rightConjugation,mul_assoc]
    rw [e,move]
  have p := hγ.defect a x y
  have q := hγ.defect x b y
  have r := hγ.defect x y c
  rw [show x*b = a*x from move x a] at q
  rw [hc] at r
  have eq : v a x - v x b + (v b y - v y c) =
      w a x y + w x y c - w x b y + (v a (x*y) - v (x*y) c) := by
    linear_combination (norm := abel) p - q + r
  exact congrArg Additive.toMul eq

include hγ in
/-- The same coefficients intertwine the product with the Γ-weighted
diagonal action on pairs of homogeneous vectors. -/
theorem inner_product (x a b : H) :
    γ a b * (γ (a*b) x / γ x (rightConjugation x (a*b))) =
    conjugationCochain ω x a b * (γ a x / γ x (rightConjugation x a) *
      (γ b x / γ x (rightConjugation x b)) * γ (rightConjugation x a) (rightConjugation x b)) := by
  let c := rightConjugation x a
  let d := rightConjugation x b
  have p := hγ.defect a b x
  have q := hγ.defect a x d
  have r := hγ.defect x c d
  rw [show x*d = b*x from move x b] at q
  rw [show x*c = a*x from move x a] at r
  have eq : v a b + (v (a*b) x - v x (c*d)) =
      w a b x + w x c d - w a x d + (v a x - v x c + (v b x - v x d) + v c d) := by
    linear_combination (norm := abel) p - q + r
  rw [map_mul]
  exact congrArg Additive.toMul eq

/-- A trivialization of ω on H gives the full-support datum F = H with
R(x,a) = γ(a,x)/γ(x,x⁻¹ax). -/
def fullSupport : TwistedEtaleDatum ω where
  H := H
  F := H
  le := le_rfl
  normal x a := (x*a*x⁻¹).property
  γ := γ
  assoc := hγ
  R x a := γ a x / γ x (rightConjugation x a)
  action x y a b p := by
    have eq : b = rightConjugation x a := mul_left_cancel
      ((show a*x = x*b from Subtype.ext p).symm.trans (move x a).symm)
    subst b
    have e : rightConjugation y (rightConjugation x a) = rightConjugation (x*y) a := by
      simp [rightConjugation,mul_assoc]
    rw [e]
    exact hγ.inner_action x y a
  product x a b c d p q := by
    have e : c = rightConjugation x a := mul_left_cancel
      ((show a*x = x*c from Subtype.ext p).symm.trans (move x a).symm)
    have f : d = rightConjugation x b := mul_left_cancel
      ((show b*x = x*d from Subtype.ext q).symm.trans (move x b).symm)
    rw [e,f]
    exact hγ.inner_product x a b
  comm a b c p := by
    change γ a b = γ a b / γ b (rightConjugation b a) * γ b c
    rw [show rightConjugation b a = c from mul_left_cancel ((move b a).trans p)]
    simp

end IsSubgroupAlgebraCochain
end CatLib
