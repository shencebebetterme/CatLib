/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 11:38:19 +08:00
-/
module

public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-! # Groups with an abelian subgroup of index two and involutions outside it -/

@[expose] public section
noncomputable section
namespace CatLib
open scoped Classical

namespace GeneralizedDihedral
abbrev Two := Multiplicative (ZMod 2)
def flip : Two := Multiplicative.ofAdd 1
theorem cases (u : Two) : u = 1 ∨ u = flip := by
  have t : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  exact (t u.toAdd).imp (congrArg Multiplicative.ofAdd) (congrArg Multiplicative.ofAdd)
@[simp] theorem flip_sq : flip * flip = 1 := by decide
@[simp] theorem flip_ne : flip ≠ 1 := by decide

variable (H : Type*) [CommGroup H]

def inversion : Two →* MulAut H :=
  MonoidHom.mk' (fun u => if u = 1 then 1 else MulEquiv.inv H) (by
    intro u v
    rcases cases u with rfl|rfl <;> rcases cases v with rfl|rfl <;>
      apply MulEquiv.ext <;> intro x <;> simp)

end GeneralizedDihedral

abbrev GeneralizedDihedral (H : Type*) [CommGroup H] :=
  SemidirectProduct H GeneralizedDihedral.Two (GeneralizedDihedral.inversion H)

namespace GeneralizedDihedral
variable {H G : Type*} [CommGroup H] [Group G]

theorem exists_iso {U : Subgroup G} (two : U.index = 2) (i : H ≃* U)
    (out : ∀ x : G, x ∉ U → x^2 = 1) : Nonempty (GeneralizedDihedral H ≃* G) := by
  obtain ⟨a,ha,cover⟩ := Subgroup.index_eq_two_iff_exists_notMem_and.mp two
  have sq1 : a*a = 1 := (sq a).symm.trans (out a ha)
  let f := U.subtype.comp i.toMonoidHom
  have mem (h : H) : f h ∈ U := (i h).property
  have inv (h : H) : a * f h = f h⁻¹ * a := by
    have e := out (a * f h) (fun z => ha ((U.mul_mem_cancel_right (mem h)).mp z))
    rw [sq,← mul_assoc] at e
    have w : a * f h * a = (f h)⁻¹ := (inv_eq_of_mul_eq_one_left e).symm
    rw [map_inv,← w,mul_assoc _ a,sq1,mul_one]
  let F : GeneralizedDihedral H → G := fun x => f x.left * (if x.right = 1 then 1 else a)
  have mul (x y : GeneralizedDihedral H) : F (x*y) = F x * F y := by
    obtain ⟨x,u⟩ := x
    obtain ⟨y,v⟩ := y
    change f (x * inversion H u y) * (if u*v = 1 then 1 else a) =
      f x * (if u = 1 then 1 else a) * (f y * (if v = 1 then 1 else a))
    rcases cases u with rfl|rfl <;> rcases cases v with rfl|rfl <;>
      simp [inversion,mul_assoc]
    · rw [inv,map_inv]
    rw [← mul_assoc a,inv,mul_assoc,sq1,mul_one,map_inv]
  let φ := MonoidHom.mk' F mul
  refine ⟨MulEquiv.ofBijective φ ⟨(injective_iff_map_eq_one φ).mpr ?_,?_⟩⟩
  · rintro ⟨x,u⟩ h
    change f x * (if u = 1 then 1 else a) = 1 at h
    rcases cases u with rfl|rfl
    · simp only [ite_true,mul_one] at h
      have e : x = 1 := i.injective ((Subtype.ext h).trans (map_one i).symm)
      subst x
      rfl
    simp only [flip_ne,ite_false] at h
    exact (ha ((U.mul_mem_cancel_left (mem x)).mp (h ▸ U.one_mem))).elim
  intro b
  rcases cover b with h|h
  · refine ⟨⟨i.symm ⟨b*a,h⟩,flip⟩,?_⟩
    change f _ * (if flip = 1 then 1 else a) = b
    rw [ite_eq_right flip_ne,show f (i.symm ⟨b*a,h⟩) = b*a from
      congrArg Subtype.val (i.apply_symm_apply _),mul_assoc,sq1,mul_one]
  refine ⟨⟨i.symm ⟨b,h⟩,1⟩,?_⟩
  change f _ * (if (1 : Two) = 1 then 1 else a) = b
  rw [ite_eq_left rfl,mul_one]
  exact congrArg Subtype.val (i.apply_symm_apply _)

end GeneralizedDihedral
end CatLib