/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:46:43 +08:00
-/
module

public import CatLib.GroupTheory.TwistedActionAlgebraHom
public import Mathlib.GroupTheory.Complement
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Tactic.FieldSimp

/-! # Coinduction with a fixed multiplier

For an action of a subgroup with multiplier restricted from the group,
coinduction consists of functions satisfying twisted left equivariance.
Twisted right shifts then act with the original multiplier. A right
transversal shows that the dimension is multiplied by the index.
-/

@[expose] public section
noncomputable section
namespace CatLib.ProjectiveRep

open Module

set_option backward.isDefEq.respectTransparency false

variable {k G M : Type*} [Field k] [Group G] [AddCommGroup M] [Module k M]
  {H : Subgroup G} (ψ : G → G → kˣ) (ρ : H → End k M)

/-- Twisted equivariant functions on the ambient group. -/
def coinduced : Submodule k (G → M) where
  carrier := {f | ∀ (a : H) (x : G), ρ a (f x) = (ψ a x : k) • f (a*x)}
  zero_mem' := by intro a x; simp
  add_mem' := by
    intro f g hf hg a x
    simp only [Pi.add_apply, map_add, hf a, hg a, smul_add]
  smul_mem' := by
    intro c f hf a x
    simp only [Pi.smul_apply, map_smul, hf a, smul_comm c]

variable {ψ} (hc : IsActionGroupoidCocycle (1 : G →* Equiv.Perm Unit) (fun _ => ψ))

include hc in
theorem cocycle_scalar (x y z : G) :
    (ψ x y : k) * ψ (x*y) z = ψ y z * (ψ x (y*z) : k) :=
  congrArg Units.val (hc.assoc () x y z)

/-- Right shift in a projective coinduction. -/
def coinducedShift (x : G) : End k (coinduced ψ ρ) where
  toFun f := ⟨fun g => (ψ g x : k) • f.val (g*x), by
    intro a g
    rw [map_smul, f.property a, smul_smul, smul_smul, cocycle_scalar hc, mul_assoc]⟩
  map_add' := by intro f g; ext x; simp [smul_add]
  map_smul' := by intro c f; ext x; simp [smul_comm c]

/-- Coinduction gives a module over the twisted group algebra of the
ambient group. -/
def coinducedAction [Fintype G] :
    TwistedActionAlgebra.algebra _ _ hc →ₐ[k] End k (coinduced ψ ρ) :=
  TwistedActionAlgebra.lift hc (fun p => coinducedShift ρ hc p.2) (by
    simp only [Fintype.sum_unique]
    ext f x
    change (ψ x 1 : k) • f.val (x * 1) = f.val x
    simp [hc.right_unit ()]) (by
    rintro ⟨⟨⟩, x⟩ ⟨⟨⟩, y⟩
    simp only [Subsingleton.elim ((1 : G →* Equiv.Perm Unit) x⁻¹ ()) (), ite_true]
    ext f g
    change (ψ g x : k) • (ψ (g*x) y : k) • f.val (g*x*y) =
      (ψ x y : k) • (ψ g (x*y) : k) • f.val (g*(x*y))
    rw [smul_smul, smul_smul, cocycle_scalar hc, mul_assoc])

variable (id : ρ 1 = 1) (mul : ∀ a b : H, ρ a * ρ b = (ψ a b : k) • ρ (a*b))

/-- Values on right coset representatives determine and freely parametrize
twisted equivariant functions. -/
def coinducedEquiv {T : Set G} (h : Subgroup.IsComplement H T) :
    coinduced ψ ρ ≃ₗ[k] (T → M) where
  toFun f t := f.val t
  invFun u := ⟨fun g => ((ψ (h.equiv g).1 (h.equiv g).2)⁻¹ : kˣ).val •
      ρ (h.equiv g).1 (u (h.equiv g).2), by
    intro a g
    dsimp only
    rw [h.equiv_mul_left]
    let b : H := (h.equiv g).1
    let t : T := (h.equiv g).2
    have eg : (b : G) * t = g := h.equiv_fst_mul_equiv_snd g
    change ρ a (((ψ b t)⁻¹ : kˣ).val • ρ b (u t)) =
      (ψ a g : k) • ((ψ (a*b : H) t)⁻¹ : kˣ).val • ρ (a*b) (u t)
    rw [map_smul, ← Module.End.mul_apply, mul, LinearMap.smul_apply, smul_smul, smul_smul]
    congr 1
    change (↑((ψ b t)⁻¹) : k) * ψ a b = (ψ a g : k) * ↑((ψ ((a : G) * b) t)⁻¹)
    rw [← eg, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val]
    field_simp
    exact cocycle_scalar hc a b t⟩
  left_inv f := by
    apply Subtype.ext
    funext g
    dsimp only
    rw [f.property, smul_smul, Units.inv_mul, one_smul]
    exact congrArg f.val (h.equiv_fst_mul_equiv_snd g)
  right_inv u := by
    funext t
    have he : h.equiv t.val = (1, t) := by
      apply h.equiv.eq_symm_apply.mp
      change t.val = (1 : G) * t.val
      rw [one_mul]
    dsimp only
    rw [he]
    change ((ψ 1 t)⁻¹ : kˣ).val • ρ 1 (u t) = u t
    simp [id, hc.left_unit ()]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include hc id mul in
/-- The coinduced degree is the index times the original degree. -/
theorem finrank_coinduced [Finite G] [FiniteDimensional k M] :
    finrank k (coinduced ψ ρ) = H.index * finrank k M := by
  obtain ⟨T, h, _⟩ := H.exists_isComplement_right 1
  let := Fintype.ofFinite T
  rw [(coinducedEquiv ρ hc id mul h).finrank_eq, finrank_pi_fintype, Finset.sum_const,
    Finset.card_univ, ← Nat.card_eq_fintype_card, h.card_right, smul_eq_mul]

end CatLib.ProjectiveRep
