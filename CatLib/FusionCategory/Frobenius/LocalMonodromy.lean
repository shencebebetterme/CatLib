/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 13:57:37 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Configuration
public import CatLib.FusionCategory.Frobenius.DiskProduct
public import CatLib.FusionCategory.Frobenius.FiniteRestriction

/-! # Local monodromy on colored configurations

Use the images of small punctured neighborhoods, including the ones
at crossings. All choices of paths to the basepoint are allowed.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
open ColoredBraid Disk Sphere ArtinBraid BraidPadding
set_option backward.isDefEq.respectTransparency false

variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} {g h : G}

def Periodic (ρ : Representation ℂ G V) (g : G) : Prop :=
  ∃ k : ℕ, 0 < k ∧ ρ (g ^ k) = 1

theorem Periodic.root {m : ℕ} (hm : 0 < m) (e : Periodic ρ (g ^ m)) : Periodic ρ g := by
  obtain ⟨k,hk,h⟩ := e
  exact ⟨m*k,Nat.mul_pos hm hk,by rw [pow_mul,h]⟩

theorem Periodic.inv (e : Periodic ρ g) : Periodic ρ g⁻¹ := by
  obtain ⟨k,hk,p⟩ := e
  refine ⟨k,hk,?_⟩
  rw [inv_pow]
  calc
    _ = ρ (g^k)⁻¹ * ρ (g^k) := by rw [p,mul_one]
    _ = 1 := by rw [← map_mul,inv_mul_cancel,map_one]

theorem Periodic.mul (e : Periodic ρ g) (f : Periodic ρ h) (c : Commute g h) :
    Periodic ρ (g*h) := by
  obtain ⟨k,hk,p⟩ := e
  obtain ⟨l,hl,q⟩ := f
  refine ⟨k*l,Nat.mul_pos hk hl,?_⟩
  rw [c.mul_pow,map_mul,pow_mul,map_pow,p,one_pow,one_mul,Nat.mul_comm k l,
    pow_mul,map_pow,q,one_pow]

variable {I : Type*} {n : ℕ} {w : Fin n → I}

theorem periodic_product {σ : Representation ℂ (stabilizer w) V}
    (period : ∀ b ∈ twists (stabilizer w), Periodic σ b)
    {a : GroupOn n} (e : TwistProduct a) : Periodic σ (e.colored w) := by
  induction e with
  | disk e => exact period _ e
  | inv _ ih => exact ih.inv
  | mul _ _ c ih jh => exact ih.mul jh (Subtype.ext c.eq)

/-- The geometric comparison needed at infinity. After finite base
change, local loops are products of commuting twists. Conversely
each disk degeneration gives a loop in some punctured neighborhood. -/
structure Peripheral (w : Fin n → I) (N : Set (Subgroup (stabilizer w))) : Prop where
  baseChange : ∀ L ∈ N, ∀ b ∈ L, ∃ m : ℕ, 0 < m ∧
    (b ^ m = 1 ∨ TwistProduct (b.val ^ m))
  transverse : ∀ b ∈ twists (stabilizer w), ∃ L ∈ N, b ∈ L

theorem Peripheral.finiteOrder {N : Set (Subgroup (stabilizer w))} (h : Peripheral w N)
    {σ : Representation ℂ (stabilizer w) V}
    (period : ∀ b ∈ twists (stabilizer w), Periodic σ b) :
    ∀ L ∈ N, ∀ b ∈ L, Periodic σ b := by
  intro L hL b hb
  obtain ⟨m,hm,e|e⟩ := h.baseChange L hL b hb
  · exact ⟨m,hm,by rw [e,map_one]⟩
  · exact Periodic.root hm (periodic_product period e)

end CatLib.Frobenius.External
