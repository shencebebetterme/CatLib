/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 01:38:46 +08:00
-/
module

public import CatLib.GroupTheory.TwistedBicharacter
public import CatLib.GroupTheory.AbelianTraceKernel
public import CatLib.GroupTheory.SymmetricMultiplier

/-! # Alternating projective characters on an abelian subgroup

The commutator of a trivialization of the restricted associator has
factor sets θ. Conversely the abelian trace theorem recovers a
trivialization from a family with trivial diagonal.
-/

@[expose] public section
noncomputable section
namespace CatLib
open AbelianThreeCocycle
open scoped IsMulCommutative Classical
set_option backward.isDefEq.respectTransparency false
variable {G A : Type*} [Group G] [CommGroup A] {ω : G → G → G → A}
  {H : Subgroup G} [IsMulCommutative H]

theorem rightConjugation_of_commute {x a : G} (e : a*x=x*a) :
    rightConjugation x a = a := by
  simp [rightConjugation,mul_assoc,e]

theorem doubleTheta_on_abelian (ω : G → G → G → A) (a b c : H) :
    doubleTheta ω a b c = ω a b c * ω b c a / ω b a c := by
  have ab : a.val*b.val = b.val*a.val := congrArg Subtype.val (mul_comm a b)
  have abc : a.val*(b.val*c.val) = b.val*c.val*a.val :=
    congrArg Subtype.val (mul_comm a (b*c))
  rw [doubleTheta,rightConjugation_of_commute abc,rightConjugation_of_commute ab]

namespace IsSubgroupAlgebraCochain
variable {ψ φ : H → H → A} (p : IsSubgroupAlgebraCochain ω H ψ)

include p in
theorem boundary_inv :
    (boundary H A ψ⁻¹).val = ((fun a b c : H => ω a b c),fun a b => ψ a b / ψ b a) := by
  apply Prod.ext
  · funext x y z
    change (ψ y z)⁻¹ * (ψ x (y*z))⁻¹ / ((ψ (x*y) z)⁻¹ * (ψ x y)⁻¹) = ω x y z
    rw [← mul_inv,← mul_inv,inv_div_inv,mul_comm (ψ (x*y) z),p,mul_div_cancel_right]
  · funext a b
    exact inv_div_inv _ _

include p in
theorem commutator_mul (a b c : H) :
    ψ a b / ψ b a * (ψ a c / ψ c a) = doubleTheta ω a b c * (ψ a (b*c) / ψ (b*c) a) := by
  have e := (boundary H A ψ⁻¹).property
  change Laws _ _ at e
  rw [p.boundary_inv] at e
  have t := e.hexagon_right a b c
  dsimp at t
  rw [doubleTheta_on_abelian]
  apply Additive.ofMul.injective
  replace t := congrArg Additive.ofMul t
  simp only [ofMul_div,ofMul_mul] at t ⊢
  linear_combination (norm := abel) -t

include p in
theorem rescaling_iff_commutator [RootableBy A ℕ] (q : IsSubgroupAlgebraCochain ω H φ) :
    (∃ s : H → A, ∀ a b, ψ a b * s (a*b) = s a * s b * φ a b) ↔
      ∀ a b, ψ a b / ψ b a = φ a b / φ b a := by
  have e : boundary H A ψ⁻¹ = boundary H A φ⁻¹ ↔
      ∀ a b, ψ a b / ψ b a = φ a b / φ b a := by
    rw [← Subtype.val_inj,p.boundary_inv,q.boundary_inv]
    simp only [Prod.mk.injEq,true_and,funext_iff]
  rw [← e,boundary_eq_iff]
  constructor
  · rintro ⟨s,hs⟩
    refine ⟨s⁻¹,fun a b => ?_⟩
    have z := congrArg Additive.ofMul (hs a b)
    apply Additive.ofMul.injective
    simp only [Pi.inv_apply,ofMul_inv,ofMul_mul,ofMul_div] at z ⊢
    linear_combination (norm := abel) z
  · rintro ⟨s,hs⟩
    refine ⟨s⁻¹,fun a b => ?_⟩
    have z := hs a b
    simp only [Pi.inv_apply] at z ⊢
    apply Additive.ofMul.injective
    replace z := congrArg Additive.ofMul z
    simp only [ofMul_inv,ofMul_mul,ofMul_div] at z ⊢
    linear_combination (norm := abel) z

end IsSubgroupAlgebraCochain

/-- A braiding with trivial diagonal on a subgroup gives a multiplication
cochain with that braiding as its commutator. -/
theorem exists_cochain_of_trivial_diagonal (B : H → H → A)
    (laws : Laws (fun a b c : H => ω a b c) B) (diag : ∀ a, B a a = 1) :
    ∃ ψ : H → H → A, IsSubgroupAlgebraCochain ω H ψ ∧ ∀ a b, ψ a b / ψ b a = B a b := by
  obtain ⟨j,hj⟩ := exists_boundary (G := H) (A := A) ⟨(_,B),laws⟩ diag
  refine ⟨j⁻¹,fun a b c => ?_,fun a b => ?_⟩
  · have e := congrArg (fun v : cocycles H A => v.val.1 a b c) hj
    change j b c * j a (b*c) / (j (a*b) c * j a b) = ω a b c at e
    simp only [Pi.inv_apply,← e]
    apply Additive.ofMul.injective
    simp only [ofMul_inv,ofMul_mul,ofMul_div]
    abel
  · have e := congrArg (fun v : cocycles H A => v.val.2 a b) hj
    exact (inv_div_inv _ _).trans e

/-- For an alternating ω-bicharacter the cohomological triviality of ω
on H follows from the two hexagons. -/
theorem exists_cochain_of_alternating [Finite H] (h : IsAssociatorCocycle ω)
    (B : H → H → A) (diag : ∀ a, B a a = 1)
    (row : ∀ a b c, B a b * B a c = doubleTheta ω a b c * B a (b*c))
    (col : ∀ a b c, (B b a)⁻¹ * (B c a)⁻¹ = doubleTheta ω a b c * (B (b*c) a)⁻¹) :
    ∃ ψ : H → H → A, IsSubgroupAlgebraCochain ω H ψ ∧ ∀ a b, ψ a b / ψ b a = B a b := by
  have laws : Laws (fun a b c : H => ω a b c) B := by
    refine ⟨fun a b c d => h a b c d,fun a b c => ?_,fun a b c => ?_⟩
    · have e := row a b c
      rw [doubleTheta_on_abelian] at e
      apply Additive.ofMul.injective
      replace e := congrArg Additive.ofMul e
      simp only [ofMul_div,ofMul_mul] at e ⊢
      linear_combination (norm := abel) -e
    · have e := col c a b
      rw [doubleTheta_on_abelian] at e
      apply Additive.ofMul.injective
      replace e := congrArg Additive.ofMul e
      simp only [ofMul_div,ofMul_mul,ofMul_inv] at e ⊢
      linear_combination (norm := abel) e
  exact exists_cochain_of_trivial_diagonal B laws diag

/-- A normal abelian subgroup with a G-invariant alternating ω-bicharacter,
encoded as a self-dual triple with trivial diagonal. -/
def DoubleTriple.Alternating {k G : Type*} [Group G] [CommGroup k] {ω : G → G → G → k}
    (P : DoubleTriple ω) : Prop :=
  P.swap = P ∧ ∀ a ∈ P.K, P.B a a = 1

end CatLib
