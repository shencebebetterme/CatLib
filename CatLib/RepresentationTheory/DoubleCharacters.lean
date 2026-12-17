/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:50:43 +08:00
-/
module

public import Mathlib.RepresentationTheory.Rep.Basic
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.GroupTheory.Index
public import Mathlib.Tactic.FieldSimp

/-! # Central actions and the finite-group double character formula -/

@[expose] public section
namespace CatLib.RepresentationTheory
open CategoryTheory

variable {G k : Type*} [Group G] [Field k]

/-- A central element `z` acts on `V` by an intertwiner. -/
def centralAction (z : Subgroup.center G) (V : Rep k G) : V ⟶ V :=
  Rep.ofHom ⟨V.ρ z, fun g => by
    rw [← Rep.ρ_mul, ← Rep.ρ_mul, Subgroup.mem_center_iff.mp z.property g]⟩

/-- As `V` varies, the action of `z` is a natural automorphism of the identity of
`Rep k G`. The inverse comes from the inverse central element. -/
def centralActionIso (k : Type*) [Field k] (z : Subgroup.center G) :
    𝟭 (Rep k G) ≅ 𝟭 (Rep k G) :=
  NatIso.ofComponents (fun V => {
    hom := centralAction z V
    inv := centralAction z⁻¹ V
    hom_inv_id := by
      ext x
      change V.ρ (z : G)⁻¹ (V.ρ z x) = x
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
    inv_hom_id := by
      ext x
      change V.ρ z (V.ρ (z : G)⁻¹ x) = x
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] })
    (fun {V W} f => by
      ext x
      exact (Rep.hom_comm_apply f (z : G) x).symm)

/-- BK (3.2.9) for conjugacy representatives `g,h`. Supply the centralizer
characters `χ,τ` extended to `G` by arbitrary values outside their centralizers.
On the summation support, only their character values are used. -/
noncomputable def doubleCharacterEntry [Fintype G] (g h : G) (χ τ : G → k) : k := by
  classical
  exact (∑ x : G, if Commute g (x * h * x⁻¹) then
      χ (x * h⁻¹ * x⁻¹) * τ (x⁻¹ * g⁻¹ * x) else 0) /
    ((Nat.card (Subgroup.centralizer ({g} : Set G)) : k) *
      (Nat.card (Subgroup.centralizer ({h} : Set G)) : k))

/-- For abelian `A` every conjugacy orbit is a singleton and both centralizers are all
of `A`. The normalized double entry is the product of two character values divided by
the group order. -/
theorem doubleCharacterEntry_comm {A : Type*} [CommGroup A] [Fintype A] [CharZero k]
    (g h : A) (χ τ : A → k) :
    doubleCharacterEntry g h χ τ = χ h⁻¹ * τ g⁻¹ / (Fintype.card A : k) := by
  have centralizer (a : A) : Subgroup.centralizer ({a} : Set A) = ⊤ := by
    apply Subgroup.centralizer_eq_top_iff_subset.mpr
    intro x _
    exact Subgroup.mem_center_iff.mpr fun y => mul_comm y x
  have order_ne_zero : (Fintype.card A : k) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [doubleCharacterEntry, Commute.all, centralizer, Nat.card_eq_fintype_card,
    mul_comm, mul_assoc]
  field_simp

end CatLib.RepresentationTheory
