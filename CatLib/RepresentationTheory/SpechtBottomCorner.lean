/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:43:50 +08:00
-/
module

public import CatLib.RepresentationTheory.SpechtBottomRows
public import CatLib.RepresentationTheory.SpechtBottomVector
public import CatLib.RepresentationTheory.SpechtRestriction

/-! # The corner of the smaller group algebra

Row symmetrization followed by restriction is injective on the image
of the color projector. Its values belong to the left ideal of the
tail projector. On the simultaneous image for a position shape `q`,
they also belong to the right ideal of the projector for `q`.
-/

@[expose] public section
noncomputable section
namespace CatLib.Specht
open Equiv
open scoped MonoidAlgebra Classical
variable (k : Type) [Field k] [CharZero k] {n : ℕ} (p : Nat.Partition n)
local notation "T" => tableau p
local notation "U" => tableau (tail p)
local notation "V" => Colors k n (depth p)
local notation "G" => Perm (Fin (depth p))
local notation "ρ" => colors k n (depth p)
local notation "π" => places k n (depth p)
local notation "E" => projector k p
local notation "R" => Tableau.rowSum k (tableau p)
local notation "C" => Tableau.columnSum k (tableau p)
local notation "B" => bottomMap p k

def rowRestriction : (V) →ₗ[k] k[G] := (B).comp ((ρ) (R))

omit [CharZero k] in
theorem rowRestriction_places (a : k[G]) (v : V) :
    rowRestriction k p ((π) a v) = a * rowRestriction k p v := by
  rw [rowRestriction,LinearMap.comp_apply,LinearMap.comp_apply,← Module.End.mul_apply,
    actions_commute,Module.End.mul_apply,bottomMap_places]

theorem rowRestriction_faithful {v : V} (fix : (ρ) (E) v = v)
    (h : rowRestriction k p v = 0) : v = 0 := by
  have alt := alternating_projector (p := p) v
  rw [fix] at alt
  have z : (ρ) (R) v = 0 := by
    apply determined_by_bottom (row_symmetric _ _)
      (row_harmonic _ _ (alt.harmonic le_rfl)) (row_support _ _ (alt.injective_support le_rfl))
    intro g
    have e := congrArg (fun a : k[G] => a.coeff g⁻¹) h
    change ((B) ((ρ) (R) v)).coeff g⁻¹ = 0 at e
    rwa [bottomMap_coeff,inv_inv] at e
  unfold projector Tableau.young at fix
  rw [map_smul,map_mul,LinearMap.smul_apply,Module.End.mul_apply,z,
    map_zero,smul_zero] at fix
  exact fix.symm

theorem rowRestriction_column (v : V) :
    ∃ a : k[G], rowRestriction k p ((ρ) (C) v) = a * projector k (tail p) := by
  let w := (ρ) (C) v
  let m : k := Fintype.card (U).rows
  let l : k := Fintype.card (T).rows
  let d : k := Fintype.card (U).columns
  let u := ((U).normalize k).choose
  have hm : m ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hd : d ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hu : u ≠ 0 := normalize_ne_zero k _
  have h : m • rowRestriction k p w = l • ((B) w * (U).rowSum k) :=
    (rows_right p k w).symm.trans (rows_left p k w)
  have e : (B) w * projector k (tail p) = (u*d) • ((B) w * (U).rowSum k) := by
    change (B) w * (u • ((U).columnSum k * (U).rowSum k)) = _
    rw [mul_smul_comm,← mul_assoc,columns_right,
      smul_mul_assoc,smul_smul]
  refine ⟨m⁻¹ • l • (u*d)⁻¹ • (B) w,?_⟩
  rw [smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,e,inv_smul_smul₀ (mul_ne_zero hu hd),
    ← h,inv_smul_smul₀ hm]

variable (q : Nat.Partition (depth p))

theorem joint_fixed_color (v : V) :
    (ρ) (E) (joint k p q v) = joint k p q v := by
  rw [joint,← Module.End.mul_apply,← mul_assoc,← map_mul,projector_idem]

theorem joint_fixed_place (v : V) :
    (π) (projector k q) (joint k p q v) = joint k p q v := by
  rw [joint,← Module.End.mul_apply,← mul_assoc,← actions_commute,mul_assoc,
    ← map_mul,projector_idem]

theorem joint_corner (v : V) :
    ∃ a : k[G], rowRestriction k p (joint k p q v) =
      projector k q * a * projector k (tail p) := by
  let w := joint k p q v
  have j : (ρ) (C) ((((T).normalize k).choose) • (ρ) (R) w) = w := by
    have f := joint_fixed_color k p q v
    unfold projector Tableau.young at f
    rw [map_smul,map_mul,LinearMap.smul_apply,Module.End.mul_apply] at f
    rw [map_smul]
    exact f
  obtain ⟨a,h⟩ := rowRestriction_column k p ((((T).normalize k).choose) • (ρ) (R) w)
  rw [j] at h
  refine ⟨a,?_⟩
  rw [mul_assoc,← h,← rowRestriction_places]
  exact congrArg (rowRestriction k p) (joint_fixed_place k p q v).symm

end CatLib.Specht
