/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:28:15 +08:00
-/
module

public import CatLib.GroupTheory.UnitaryThreeFlip
public import CatLib.GroupTheory.UnitaryTraceField
public import Mathlib.GroupTheory.Solvable

/-! # The opposite SU₃ root groups generate a perfect subgroup

Two antidiagonal elements act with distinct multipliers both on the
quotient of the unipotent subgroup by its center and on that center.
Comparing the conjugates first gives the center and then every root
element in the commutator subgroup. This also handles the field of
nine elements, where a copy of SL₂ over the fixed field is solvable.
-/

public section
namespace CatLib.Unitary.Three

open Matrix Subgroup
open scoped MatrixGroups commutatorElement

variable {F : Type*} [Field F] [StarRing F] {Q : ℕ}

/-- All first coordinates occur. -/
theorem exists_root [Finite F] (hq : 2 ≤ Q) (card : Nat.card F = Q^2)
    (frob : ∀ x : F, star x = x^Q) (x : F) : ∃ y, Root x y := by
  obtain ⟨y,hy⟩ := exists_trace hq card frob (-(star x * x)) (by rw [star_neg,star_mul,star_star])
  exact ⟨y,by rw [Root,hy,neg_add_cancel]⟩

private theorem scaled_root {b x y : F} (nb : b ≠ 0) (h : Root x y) :
    Root (scale b * x) (star b * b * y) := by
  simpa only [scale_norm nb] using h.scaled (scale b)

variable {H : Subgroup SL(3,F)}

private theorem compare_flips {t b : F}
    (up : ∀ x y : F, Root x y → upper x y ∈ H)
    {g k : SL(3,F)} (hg : g ∈ H) (hk : k ∈ H)
    (gt : ∀ x y : F, g * upper x y * g⁻¹ = lower (scale t * x) (star t * t * y))
    (kb : ∀ x y : F, k * upper x y * k⁻¹ = lower (scale b * x) (star b * b * y))
    {x y : F} (h : Root x y) :
    lower (scale t*x) (star t*t*y) * (lower (scale b*x) (star b*b*y))⁻¹ ∈ ⁅H,H⁆ := by
  have p := commutator_mem_commutator hg (up _ _ h)
  have q := commutator_mem_commutator hk (up _ _ h)
  rw [commutatorElement_def,gt] at p
  rw [commutatorElement_def,kb] at q
  simpa only [_root_.mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel_left] using
    (⁅H,H⁆).mul_mem p ((⁅H,H⁆).inv_mem q)

private theorem lower_derived [Finite F] (hq : 2 ≤ Q) (card : Nat.card F = Q^2)
    (frob : ∀ x : F, star x = x^Q) {t b : F} (nt : t ≠ 0) (nb : b ≠ 0)
    (diff : star t * t ≠ star b * b)
    (cmp : ∀ {x y : F}, Root x y →
      lower (scale t*x) (star t*t*y) * (lower (scale b*x) (star b*b*y))⁻¹ ∈ ⁅H,H⁆) :
    ∀ x y : F, Root x y → lower x y ∈ ⁅H,H⁆ := by
  have nd := sub_ne_zero.mpr diff
  have central (z : F) (hz : star z + z = 0) : lower 0 z ∈ ⁅H,H⁆ := by
    let w := z / (star t * t - star b * b)
    have hw : star w = -w := by
      unfold w
      rw [star_div₀,star_sub,star_mul,star_star,star_mul,star_star,
        eq_neg_of_add_eq_zero_left hz,neg_div]
    have root : Root 0 w := by simp [Root,hw]
    have a := cmp root
    rw [lower_inv (scaled_root nb root),lower_mul] at a
    have eq : star t * t * w + star (star b * b * w) = z := by
      rw [star_mul,star_mul,star_star,hw,neg_mul,mul_comm (star t * t),← sub_eq_add_neg,
        ← mul_sub,div_mul_cancel₀ _ nd]
    simpa only [mul_zero,neg_zero,zero_add,star_zero,zero_mul,sub_zero,eq] using a
  have s : scale t - scale b ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    exact diff (by rw [← scale_norm nt,← scale_norm nb,h])
  intro x y h
  let z := x / (scale t - scale b)
  obtain ⟨w,r⟩ := exists_root hq card frob z
  have a := cmp r
  rw [lower_inv (scaled_root nb r),lower_mul] at a
  have ra := (scaled_root nt r).mul (scaled_root nb r).inv
  have eq : scale t*z + -(scale b*z) = x := by
    rw [← sub_eq_add_neg,← sub_mul,mul_div_cancel₀ _ s]
  rw [eq] at ra a
  have finish (v : F) (rv : Root x v) (av : lower x v ∈ ⁅H,H⁆) : lower x y ∈ ⁅H,H⁆ := by
    have hz : star (y-v) + (y-v) = 0 := by
      rw [star_sub]
      unfold Root at h rv
      linear_combination h - rv
    have c := (⁅H,H⁆).mul_mem av (central _ hz)
    rwa [lower_mul,add_zero,mul_zero,sub_zero,add_sub_cancel] at c
  exact finish _ ra a

/-- The commutator subgroup contains both root groups. -/
theorem derived [Finite F] (hq : 3 ≤ Q) (card : Nat.card F = Q^2)
    (frob : ∀ x : F, star x = x^Q)
    (up : ∀ x y : F, Root x y → upper x y ∈ H)
    (lo : ∀ x y : F, Root x y → lower x y ∈ H) :
    ∀ x y : F, Root x y → upper x y ∈ ⁅H,H⁆ ∧ lower x y ∈ ⁅H,H⁆ := by
  obtain ⟨t,b,a,ht,nt,nb,r,diff⟩ := exists_diff_norm hq card frob
  have rt : Root 0 t := by simp [Root,ht]
  obtain ⟨g,hg,gt⟩ := flip up rt nt (lo _ _ rt)
  obtain ⟨k,hk,kb⟩ := flip up r nb (lo _ _ r)
  have hd := lower_derived (by omega) card frob nt nb diff (compare_flips up hg hk gt kb)
  intro x y h
  refine ⟨?_,hd _ _ h⟩
  have p := commutator_mem_commutator hg (up x y h)
  rw [commutatorElement_def,gt] at p
  exact (⁅H,H⁆).inv_mem_iff.mp (((⁅H,H⁆).mul_mem_cancel_left (hd _ _ (scaled_root nt h))).mp p)

/-- In a solvable subgroup containing the upper root group there are
no nonidentity elements of the opposite root group. -/
theorem excludes_lower [Finite F] (hq : 3 ≤ Q) (card : Nat.card F = Q^2)
    (frob : ∀ x : F, star x = x^Q) (sol : Group.IsSolvable H)
    (up : ∀ x y : F, Root x y → upper x y ∈ H)
    {a b : F} (h : Root a b) (n : b ≠ 0) (l : lower a b ∈ H) : False := by
  have lo := opposite up h n l
  let X := {g : SL(3,F) | ∃ x y : F, Root x y ∧ (g = upper x y ∨ g = lower x y)}
  let K := closure X
  have le : K ≤ H := by
    apply (closure_le H).mpr
    rintro _ ⟨x,y,r,rfl|rfl⟩
    · exact up x y r
    · exact lo x y r
  have ku : ∀ x y : F, Root x y → upper x y ∈ K :=
    fun x y r => subset_closure (k := X) ⟨x,y,r,Or.inl rfl⟩
  have kl : ∀ x y : F, Root x y → lower x y ∈ K :=
    fun x y r => subset_closure (k := X) ⟨x,y,r,Or.inr rfl⟩
  have d := derived hq card frob ku kl
  have perf : K ≤ ⁅K,K⁆ := by
    apply (closure_le ⁅K,K⁆).mpr
    rintro _ ⟨x,y,r,rfl|rfl⟩
    · exact (d x y r).1
    · exact (d x y r).2
  have : Group.IsSolvable K :=
    Group.isSolvable_of_isSolvable_injective (inclusion_injective le)
  have : Nontrivial K := by
    refine ⟨⟨⟨upper a b,ku a b h⟩,1,fun e => n ?_⟩⟩
    exact (upper_injective ((congrArg Subtype.val e).trans upper_zero.symm)).2
  have lt := Group.IsSolvable.commutator_lt_top_of_nontrivial K
  rw [← map_subtype_lt_map_subtype (G' := K), map_subtype_commutator,
    ← MonoidHom.range_eq_map, range_subtype] at lt
  exact lt.not_ge perf

end CatLib.Unitary.Three
