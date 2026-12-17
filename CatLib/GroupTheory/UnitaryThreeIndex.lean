/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:30:46 +08:00
-/
module

public import CatLib.GroupTheory.UnitaryThreePerfect
public import CatLib.GroupTheory.UnitaryThreeModel
public import Mathlib.GroupTheory.Index

/-! # Large unipotent orbits in the rank-one unitary group

In the isotropic model of SU₃(Q) the upper root subgroup has order Q³.
If a point with solvable stabilizer is fixed by this subgroup, the
opposite root group acts freely at that point.
-/

public section
namespace CatLib.Unitary.Three

open Matrix Subgroup
open scoped MatrixGroups

variable {F : Type*} [Field F] [StarRing F] [Finite F] {Q : ℕ}

theorem unipotent_card (hq : 2 ≤ Q) (card : Nat.card F = Q^2)
    (frob : ∀ x : F, star x = x^Q) : Nat.card (unipotent F) = Q^3 := by
  choose y hy using exists_root hq card frob
  let Z := {z : F // star z + z = 0}
  have root (x : F) (z : Z) : Root x (y x + z.val) := by
    have a := hy x
    have b : star z.val + z.val = 0 := z.property
    unfold Root at *
    rw [star_add]
    linear_combination a + b
  let f : F × Z → unipotent F := fun p => ⟨upper p.1 (y p.1 + p.2.val),
    ⟨_,_,root p.1 p.2,rfl⟩⟩
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨x,z⟩ ⟨x',z'⟩ h
      obtain ⟨e,d⟩ := upper_injective (congrArg Subtype.val h)
      change x = x' at e
      subst x'
      exact Prod.ext rfl (Subtype.ext (add_left_cancel d))
    · rintro ⟨g,x,v,h,rfl⟩
      have hz : star (v-y x) + (v-y x) = 0 := by
        have a := hy x
        unfold Root at h a
        rw [star_sub]
        linear_combination h - a
      refine ⟨(x,⟨v-y x,hz⟩), Subtype.ext ?_⟩
      change upper x (y x + (v-y x)) = upper x v
      rw [add_sub_cancel]
  rw [← Nat.card_congr (Equiv.ofBijective f bij), Nat.card_prod,card]
  unfold Z
  rw [trace_card hq card frob,pow_succ Q 2]

/-- A point fixed by the upper subgroup and with solvable stabilizer
has at least Q³ translates under the opposite group. -/
theorem index_of_upper (hq : 3 ≤ Q) (card : Nat.card F = Q^2)
    (frob : ∀ x : F, star x = x^Q) (K : Subgroup (model F)) (sol : Group.IsSolvable K)
    (mem : ∀ u : unipotent F, inclusion unipotent_le u ∈ K) : Q^3 ≤ K.index := by
  let H := K.map (model F).subtype
  have sh : Group.IsSolvable H :=
    Group.isSolvable_of_surjective ((model F).subtype.subgroupMap_surjective K)
  have up : ∀ x y : F, Root x y → upper x y ∈ H := fun x y r =>
    mem_map_of_mem (model F).subtype (mem ⟨_,x,y,r,rfl⟩)
  let w : model F := ⟨swap F,swap_mem⟩
  let L := (MulAut.conj w).toMonoidHom.comp (inclusion (unipotent_le (F := F)))
  have triv (u : unipotent F) (h : L u ∈ K) : u = 1 := by
    have l : (L u).val ∈ H := mem_map_of_mem (model F).subtype h
    have wi : w⁻¹ = w := inv_eq_of_mul_eq_one_right (Subtype.ext (swap_sq F))
    change (w * inclusion unipotent_le u * w⁻¹).val ∈ H at l
    rw [wi,Subgroup.coe_mul,Subgroup.coe_mul] at l
    change swap F * u.val * swap F ∈ H at l
    obtain ⟨a,b,r,e⟩ := u.property
    rw [e,swap_upper] at l
    by_cases n : b = 0
    · have ha : a = 0 := by_contra fun ne => r.ne ne n
      exact Subtype.ext (e.trans (by rw [ha,n]; exact upper_zero))
    exact (excludes_lower hq card frob sh up r n l).elim
  let f : unipotent F → model F ⧸ K := fun u => QuotientGroup.mk (L u)
  have inj : Function.Injective f := by
    intro u v h
    apply inv_mul_eq_one.mp
    apply triv
    rw [map_mul,map_inv]
    exact QuotientGroup.eq.mp h
  rw [← unipotent_card (by omega) card frob]
  exact Nat.card_le_card_of_injective f inj

end CatLib.Unitary.Three
