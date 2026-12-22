/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 09:48:53 +08:00
-/
module

public import CatLib.GroupTheory.PerfectBicharacter
public import CatLib.GroupTheory.SubgroupAlgebraCochain
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

/-! # Bitransitive coset actions and commutator pairings

Nikshych–Riepel (8)–(9) and Proposition 5.2. The two axes need only be
commuting normal subgroups of equal order. A single transitivity condition
and a single radical test imply all three conditions of the proposition.
-/

@[expose] public section
namespace CatLib.Bitransitive

variable {Γ A : Type*} [Group Γ] [CommGroup A] (L : Subgroup Γ) (μ : L → L → A)
    (law : IsSubgroupAlgebraCochain (fun _ _ _ => 1) L μ)
    (H K : Subgroup Γ)

def alt (x : ↥(H ⊓ L : Subgroup Γ)) (y : ↥(K ⊓ L : Subgroup Γ)) : A :=
  μ ⟨x.val,x.property.2⟩ ⟨y.val,y.property.2⟩ / μ ⟨y.val,y.property.2⟩ ⟨x.val,x.property.2⟩

theorem flip (x : ↥(H ⊓ L : Subgroup Γ)) (y : ↥(K ⊓ L : Subgroup Γ)) :
    alt L μ K H y x = (alt L μ H K x y)⁻¹ := (inv_div _ _).symm

variable (comm : ∀ {x y}, x ∈ H → y ∈ K → x*y = y*x)

include law in
theorem row_mul (a b c : L) (ab : a.val*b.val=b.val*a.val) (ac : a.val*c.val=c.val*a.val) :
    μ a (b*c) / μ (b*c) a = μ a b / μ b a * (μ a c / μ c a) := by
  have e := congrArg Additive.ofMul (law a b c)
  have f := congrArg Additive.ofMul (law b c a)
  have g := congrArg Additive.ofMul (law b a c)
  rw [show a*b=b*a from Subtype.ext ab] at e
  rw [show a*c=c*a from Subtype.ext ac] at g
  apply Additive.ofMul.injective
  simp only [one_mul,ofMul_div,ofMul_mul] at e f g ⊢
  linear_combination (norm := abel) g - e - f

include law comm in
theorem row (x : ↥(H ⊓ L : Subgroup Γ)) (y z : ↥(K ⊓ L : Subgroup Γ)) :
    alt L μ H K x (y*z) = alt L μ H K x y * alt L μ H K x z :=
  row_mul L μ law ⟨_,x.property.2⟩ ⟨_,y.property.2⟩ ⟨_,z.property.2⟩
    (comm x.property.1 y.property.1) (comm x.property.1 z.property.1)

include law comm in
theorem col (y : ↥(K ⊓ L : Subgroup Γ)) (x z : ↥(H ⊓ L : Subgroup Γ)) :
    alt L μ H K (x*z) y = alt L μ H K x y * alt L μ H K z y := by
  apply inv_injective
  rw [mul_inv,← flip,← flip,← flip]
  exact row L μ law K H (fun hy hx => (comm hx hy).symm) y x z

/-- The radical on the first axis vanishes. -/
def Separates : Prop :=
  ∀ x : ↥(H ⊓ L : Subgroup Γ), (∀ y : ↥(K ⊓ L : Subgroup Γ), alt L μ H K x y = 1) → x = 1

include law comm in
theorem abelian (sep : Separates L μ H K) : IsMulCommutative ↥(H ⊓ L : Subgroup Γ) := by
  refine ⟨⟨fun a b => div_eq_one.mp (sep (a*b/(b*a)) fun y => ?_)⟩⟩
  let f : ↥(H ⊓ L : Subgroup Γ) →* A := MonoidHom.mk' (fun x => alt L μ H K x y) (col L μ law H K comm y)
  change f (a*b/(b*a)) = 1
  rw [map_div,map_mul,map_mul,mul_comm,div_self']

/-- Conditions (i), (ii), and (iii), with the axes intersected with L. -/
def Admissible : Prop :=
  H ⊔ L = ⊤ ∧ K ⊔ L = ⊤ ∧
  IsMulCommutative ↥(H ⊓ L : Subgroup Γ) ∧ IsMulCommutative ↥(K ⊓ L : Subgroup Γ) ∧
  Separates L μ H K ∧ Separates L μ K H

section
variable {k : Type*} [Field k] [CharZero k] [Finite Γ]
    (ν : L → L → kˣ) (coc : IsSubgroupAlgebraCochain (fun _ _ _ => 1) L ν)
    [H.Normal] [K.Normal]

include coc comm in
theorem admissible_iff (eq : Nat.card H = Nat.card K) :
    Admissible L ν H K ↔ K ⊔ L = ⊤ ∧ Separates L ν H K := by
  refine ⟨fun h => ⟨h.2.1,h.2.2.2.2.1⟩,?_⟩
  rintro ⟨full,sep⟩
  obtain ⟨le,e⟩ := FinitePairing.order (alt L ν H K)
    (col L ν coc H K comm) (row L ν coc H K comm) sep
  obtain ⟨h,d⟩ := (FinitePairing.cover H K L full le).mp eq
  have rev : Separates L ν K H := by
    intro y hy
    exact e.mp d y fun x => inv_eq_one.mp ((flip L ν H K x y).symm.trans (hy x))
  exact ⟨h,full,abelian L ν coc H K comm sep,
    abelian L ν coc K H (fun hy hx => (comm hx hy).symm) rev,sep,rev⟩

end
end CatLib.Bitransitive
