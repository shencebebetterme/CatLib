/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:20:31 +08:00
-/
module

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.SetTheory.Cardinal.Finite

/-! # Unitary embeddings from invariant forms

A faithful determinant-one representation preserving a form with Gram
matrix PᴴP embeds in the special unitary group. Conjugating by P takes
the form to the standard one. Orthogonal sum with a trivial representation
allows arbitrary larger dimensions.
-/

public section
namespace CatLib.Unitary

open Matrix
open scoped Matrix

variable {ι κ F G : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Field F] [StarRing F] [Group G]

/-- Transport the invariant form to the standard Hermitian form by a
change of basis. -/
theorem exists_special (e : ι ≃ κ) (ρ : G →* Matrix ι ι F)
    (inj : Function.Injective ρ) (hdet : ∀ g, (ρ g).det = 1)
    (P : Matrix ι ι F) (hp : IsUnit P)
    (pres : ∀ g, (ρ g)ᴴ * (Pᴴ * P) * ρ g = Pᴴ * P) :
    ∃ f : G →* specialUnitaryGroup κ F, Function.Injective f := by
  have h := (isUnit_iff_isUnit_det P).mp hp
  let c : G →* Matrix ι ι F := {
    toFun g := P * ρ g * P⁻¹
    map_one' := by rw [map_one,mul_one,mul_nonsing_inv P h]
    map_mul' a b := by
      rw [map_mul, mul_assoc _ P⁻¹, ← mul_assoc P⁻¹, nonsing_inv_mul_cancel_left P _ h]
      simp only [mul_assoc] }
  have left (g : G) : P⁻¹ * c g * P = ρ g := by
    change P⁻¹ * (P * ρ g * P⁻¹) * P = _
    rw [← mul_assoc P⁻¹, nonsing_inv_mul_cancel_left P _ h, nonsing_inv_mul_cancel_right P _ h]
  have mem (g : G) : reindexAlgEquiv F F e (c g) ∈ specialUnitaryGroup κ F := by
    rw [mem_specialUnitaryGroup_iff, det_reindexAlgEquiv]
    refine ⟨?_, (det_conj hp (ρ g)).trans (hdet g)⟩
    refine (submatrix_equiv_mem_unitary (A := c g) (e₁ := e.symm) (e₂ := e.symm)).mpr ?_
    change c g ∈ unitaryGroup ι F
    rw [mem_unitaryGroup_iff',star_eq_conjTranspose]
    change (P * ρ g * P⁻¹)ᴴ * (P * ρ g * P⁻¹) = 1
    rw [conjTranspose_mul,conjTranspose_mul]
    calc
      _ = (P⁻¹)ᴴ * ((ρ g)ᴴ * (Pᴴ * P) * ρ g) * P⁻¹ := by simp only [mul_assoc]
      _ = (P * P⁻¹)ᴴ * (P * P⁻¹) := by rw [pres, conjTranspose_mul]; simp only [mul_assoc]
      _ = 1 := by rw [mul_nonsing_inv P h,conjTranspose_one,one_mul]
  let f : G →* specialUnitaryGroup κ F := {
    toFun g := ⟨_,mem g⟩
    map_one' := Subtype.ext (by simp)
    map_mul' a b := Subtype.ext (by simp) }
  refine ⟨f, fun a b hab => inj ?_⟩
  have eq : c a = c b := (reindexAlgEquiv F F e).injective (congrArg Subtype.val hab)
  rw [← left a, eq, left]

/-- Add trivial summands to a faithful special unitary representation. -/
theorem exists_special_of_le {n : ℕ} (dn : Nat.card ι ≤ n) (ρ : G →* Matrix ι ι F)
    (inj : Function.Injective ρ) (hdet : ∀ g, (ρ g).det = 1)
    (P : Matrix ι ι F) (hp : IsUnit P)
    (pres : ∀ g, (ρ g)ᴴ * (Pᴴ * P) * ρ g = Pᴴ * P) :
    ∃ f : G →* specialUnitaryGroup (Fin n) F, Function.Injective f := by
  obtain ⟨f,hf⟩ := exists_special (Equiv.refl ι) ρ inj hdet P hp pres
  let κ := Fin (n - Nat.card ι)
  let e : ι ⊕ κ ≃ Fin n := Fintype.equivOfCardEq (by
    unfold κ
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, ← Nat.card_eq_fintype_card]
    omega)
  let t : G →* Matrix (ι ⊕ κ) (ι ⊕ κ) F := {
    toFun g := fromBlocks (f g).val 0 0 1
    map_one' := by simp
    map_mul' a b := by simp [fromBlocks_multiply] }
  refine exists_special e t ?_ ?_ 1 isUnit_one ?_
  · intro a b hab
    exact hf (Subtype.ext (fromBlocks_inj.mp hab).1)
  · intro g
    change (fromBlocks (f g).val 0 0 (1 : Matrix κ κ F)).det = 1
    rw [det_fromBlocks_zero₂₁,det_one,mul_one]
    exact (mem_specialUnitaryGroup_iff.mp (f g).property).2
  · intro g
    have u := mem_unitaryGroup_iff'.mp (mem_specialUnitaryGroup_iff.mp (f g).property).1
    rw [star_eq_conjTranspose] at u
    simp [t,fromBlocks_conjTranspose,fromBlocks_multiply,u]

end CatLib.Unitary
