/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 12:19:33 +08:00
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.LinearAlgebra.Basis.Submodule
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.LinearCombination

/-! # The twisted algebra of an action groupoid with finitely many objects

For a permutation action ρ and a normalized groupoid cocycle θ, the algebra
has one basis element [s,x] for each arrow from ρ(x⁻¹)s to s. Composition
of composable arrows is scaled by θ, and all other products are zero.
-/

@[expose] public section
noncomputable section
namespace CatLib
open scoped BigOperators Classical
variable {G X k : Type*} [Group G] [Field k]

/-- A normalized two-cocycle on the action groupoid satisfies
θ(s,x,y)θ(s,xy,z) = θ(x⁻¹s,y,z)θ(s,x,yz). -/
structure IsActionGroupoidCocycle (ρ : G →* Equiv.Perm X) (θ : X → G → G → kˣ) : Prop where
  left_unit (s : X) (y : G) : θ s 1 y = 1
  right_unit (s : X) (x : G) : θ s x 1 = 1
  assoc (s : X) (x y z : G) : θ s x y * θ s (x*y) z = θ (ρ x⁻¹ s) y z * θ s x (y*z)

namespace TwistedActionAlgebra
variable (ρ : G →* Equiv.Perm X) (θ : X → G → G → kˣ)
local notation "V" => X × G → k

/-- Left multiplication by the arrow [s,x] on the space of functions on arrows. -/
def regular (a : X × G) : Module.End k V where
  toFun f b := if b.1 = a.1 then
    (θ a.1 a.2 (a.2⁻¹*b.2) : k) * f (ρ a.2⁻¹ a.1, a.2⁻¹*b.2) else 0
  map_add' f g := by funext b; by_cases e : b.1 = a.1 <;> simp [e, mul_add]
  map_smul' r f := by funext b; by_cases e : b.1 = a.1 <;> simp [e, mul_left_comm]

variable (h : IsActionGroupoidCocycle ρ θ)
include h
/-- Multiplication of the regular operators is scaled groupoid composition. -/
theorem regular_mul (a b : X × G) :
    regular ρ θ a * regular ρ θ b = if ρ a.2⁻¹ a.1 = b.1 then
      (θ a.1 a.2 b.2 : k) • regular ρ θ (a.1, a.2*b.2) else 0 := by
  obtain ⟨s,x⟩ := a
  obtain ⟨t,y⟩ := b
  ext f ⟨v,z⟩
  by_cases e : ρ x⁻¹ s = t
  · subst t
    by_cases hv : v = s
    · subst v
      have eq := congrArg Units.val (h.assoc s x y (y⁻¹*(x⁻¹*z)))
      simp only [Units.val_mul, mul_inv_cancel_left] at eq
      simp only [regular, Module.End.mul_apply, eq_self, ite_true,
        LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul,
        mul_inv_rev, map_mul, Equiv.Perm.mul_apply, mul_assoc]
      linear_combination -f (ρ y⁻¹ (ρ x⁻¹ s), y⁻¹*(x⁻¹*z)) * eq
    · simp [regular, hv, Module.End.mul_apply]
  · simp [regular, e, Module.End.mul_apply, -map_inv]

variable [Fintype X]
/-- The sum of the identity arrows [s,1] acts as the identity operator. -/
theorem regular_one : ∑ s : X, regular ρ θ (s,1) = 1 := by
  ext f ⟨s,z⟩
  simp [regular, h.left_unit, Finset.sum_apply, eq_comm]

/-- The span of the regular operators is the twisted groupoid algebra. -/
def algebra : Subalgebra k (Module.End k V) := by
  let S := Submodule.span k (Set.range (regular ρ θ))
  have mem (a : X × G) : regular ρ θ a ∈ S := Submodule.subset_span (Set.mem_range_self a)
  apply S.toSubalgebra ((regular_one ρ θ h) ▸ S.sum_mem (fun s _ => mem (s,1)))
  intro u v hu hv
  apply Submodule.span_induction₂ (p := fun a b _ _ => a*b ∈ S) _ _ _ _ _ _ _ hu hv
  · rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
    rw [regular_mul ρ θ h]
    split
    · exact S.smul_mem _ (mem _)
    · exact S.zero_mem
  · simp
  · simp
  · intro a b c _ _ _ ha hb; simpa only [add_mul] using S.add_mem ha hb
  · intro a b c _ _ _ hb hc; simpa only [mul_add] using S.add_mem hb hc
  · intro r a b _ _ hab; simpa only [smul_mul_assoc] using S.smul_mem r hab
  · intro r a b _ _ hab; simpa only [mul_smul_comm] using S.smul_mem r hab

omit [Fintype X] in
/-- Evaluation on the indicator of all identity arrows separates the regular operators. -/
theorem regular_independent : LinearIndependent k (regular ρ θ) := by
  rw [linearIndependent_iff']
  intro s c eq i hi
  let v : V := fun p => if p.2 = 1 then 1 else 0
  have eval (a : X × G) : regular ρ θ a v i = if a = i then 1 else 0 := by
    obtain ⟨s,x⟩ := a
    obtain ⟨t,y⟩ := i
    by_cases hs : t = s
    · subst t
      by_cases hx : x = y
      · subst y; simp [regular, v, h.right_unit]
      · simp [regular, v, hx, inv_mul_eq_one]
    · simp [regular, v, hs, Ne.symm hs]
  have eq' := congrArg (fun f : Module.End k V => f v i) eq
  simpa only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, eval, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', hi, ite_true,
    LinearMap.zero_apply, Pi.zero_apply] using eq'

/-- The homogeneous arrows form a basis of the actual associative algebra. -/
def basis : Module.Basis (X × G) k (algebra ρ θ h) := Module.Basis.span (regular_independent ρ θ h)

@[simp] theorem basis_val (a : X × G) : (basis ρ θ h a).val = regular ρ θ a :=
  Module.Basis.coe_span_apply _ _

/-- The multiplication table [s,x][t,y] = θ(s,x,y)[s,xy] when t = x⁻¹s. -/
theorem basis_mul (a b : X × G) : basis ρ θ h a * basis ρ θ h b = if ρ a.2⁻¹ a.1 = b.1 then
    (θ a.1 a.2 b.2 : k) • basis ρ θ h (a.1,a.2*b.2) else 0 := by
  apply Subtype.ext
  change (basis ρ θ h a).val * (basis ρ θ h b).val = _
  rw [basis_val, basis_val, regular_mul ρ θ h]
  split <;> simp [basis_val]

/-- The identity is the sum of the identity arrows, 1 = ∑_s [s,1]. -/
theorem sum_basis_one : ∑ s : X, basis ρ θ h (s,1) = 1 := by
  apply Subtype.ext
  simpa using regular_one ρ θ h

end TwistedActionAlgebra
end CatLib
