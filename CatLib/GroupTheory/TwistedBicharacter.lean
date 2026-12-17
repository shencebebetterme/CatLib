/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 14:36:16 +08:00
-/
module

public import CatLib.GroupTheory.AssociatorTransgression

/-! # Invariant twisted bicharacters of commuting normal subgroups

For right modules the two projective character laws are expressed using θ
on B and on its inverse transpose. This form of the equations makes the
symmetry under Müger centralization explicit. Compare Naidu, Nikshych and
Witherspoon, *Fusion subcategories of representation categories of twisted
quantum doubles of finite groups*, §5.
-/

@[expose] public section
namespace CatLib
variable {G A : Type*} [Group G] [CommGroup A]

/-- An equivariant family of θ_a-projective characters of H, indexed by K.
Conjugation along x : a → c transports the scalar on b to the one on d = x⁻¹bx. -/
structure IsInvariantProjectiveFamily (ω : G → G → G → A) (K H : Subgroup G)
    (B : G → G → A) : Prop where
  /-- Each row B(a,−) has factor set θ_a on H. -/
  mul : ∀ {a b c}, a ∈ K → b ∈ H → c ∈ H →
    B a b * B a c = doubleTheta ω a b c * B a (b*c)
  /-- Transport compares the two composites bx = xd in the conjugation groupoid. -/
  invariant : ∀ {a b c d x}, a ∈ K → b ∈ H → a*x=x*c → b*x=x*d →
    doubleTheta ω a b x * B c d = doubleTheta ω a x d * B a b

/-- The group-theoretic parameters (K,H,B) for fusion subcategories of D^ω(G).
The function B is extended by 1 off K × H, fixing a unique total representative. -/
@[ext] structure DoubleTriple (ω : G → G → G → A) where
  /-- Allowed fluxes K. -/
  K : Subgroup G
  /-- The subgroup H required to act by scalars on each flux. -/
  H : Subgroup G
  /-- The scalar B(a,b) for a ∈ K and b ∈ H. -/
  B : G → G → A
  /-- K is invariant under conjugation by G. -/
  normalK : K.Normal
  /-- H is invariant under conjugation by G. -/
  normalH : H.Normal
  /-- Every a ∈ K commutes with every b ∈ H. -/
  commute : ∀ {a b}, a ∈ K → b ∈ H → a*b=b*a
  /-- The unique extension B(a,b)=1 away from K × H. -/
  outside : ∀ {a b}, ¬(a ∈ K ∧ b ∈ H) → B a b = 1
  /-- Equivariant projective multiplicativity in H. -/
  rows : IsInvariantProjectiveFamily ω K H B
  /-- Equivariant projective multiplicativity of (b,a) ↦ B(a,b)⁻¹ in K. -/
  columns : IsInvariantProjectiveFamily ω H K (fun b a => (B a b)⁻¹)

namespace DoubleTriple
variable {ω : G → G → G → A} (P : DoubleTriple ω)

/-- The centralizer parameters (H,K,(Bᵀ)⁻¹). -/
def swap : DoubleTriple ω where
  K := P.H
  H := P.K
  B b a := (P.B a b)⁻¹
  normalK := P.normalH
  normalH := P.normalK
  commute hb ha := (P.commute ha hb).symm
  outside h := by rw [P.outside (fun e => h e.symm), inv_one]
  rows := P.columns
  columns := by simpa only [inv_inv] using P.rows

@[simp] theorem swap_swap : P.swap.swap = P := by
  refine DoubleTriple.ext ?_ ?_ ?_
  · rfl
  · rfl
  funext a b
  exact inv_inv _

theorem mem_conjugate {a b x : G} (ha : a ∈ P.K) (p : a*x=x*b) : b ∈ P.K := by
  have e : x⁻¹*a*x=b := by rw [mul_assoc,p,inv_mul_cancel_left]
  exact e ▸ P.normalK.conj_mem' a ha x

theorem B_one (n : IsNormalizedAssociator ω) {a : G} (ha : a ∈ P.K) : P.B a 1 = 1 := by
  have e := P.rows.mul ha P.H.one_mem P.H.one_mem
  simpa [doubleTheta,n.left,n.middle,n.right] using e

end DoubleTriple
end CatLib
