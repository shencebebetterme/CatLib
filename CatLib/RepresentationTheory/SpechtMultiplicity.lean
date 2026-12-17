/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:48:31 +08:00
-/
module

public import CatLib.RepresentationTheory.SpechtOccurrence

/-! # The symmetric group action on the first multiplicity space

At the first occurrence of `p`, the full image of the color projector is
the tail Specht module as a representation of the position group. The
intertwiner is explicit: symmetrize in rows, then evaluate on words
listing the boxes below the first row.
-/

@[expose] public section
noncomputable section
namespace CatLib.Specht
open Equiv
open scoped MonoidAlgebra
variable (k : Type) [Field k] [CharZero k] {n : ℕ} (p : Nat.Partition n)

abbrev firstImage := LinearMap.range (colors k n (depth p) (projector k p))

local notation "G" => Perm (Fin (depth p))
local notation "π" => places k n (depth p)
local notation "E" => colors k n (depth p) (projector k p)

theorem firstImage_fixed (x : firstImage k p) : (E) x.val = x.val := by
  obtain ⟨_,v,rfl⟩ := x
  change (E) ((E) v) = (E) v
  rw [← Module.End.mul_apply,← map_mul,projector_idem]

/-- The group algebra of the positions preserves the color image. -/
def actOnFirst (a : k[G]) (x : firstImage k p) : firstImage k p :=
  ⟨(π) a x.val,(π) a x.val,by
    rw [← Module.End.mul_apply,actions_commute,Module.End.mul_apply,firstImage_fixed]⟩

theorem rowRestriction_mem (x : firstImage k p) :
    rowRestriction k p x.val ∈ space k (tail p) := by
  let T := tableau p
  let w := (T.normalize k).choose • colors k n (depth p) (T.rowSum k) x.val
  have h : colors k n (depth p) (T.columnSum k) w = x.val := by
    have fix := firstImage_fixed k p x
    unfold projector Tableau.young at fix
    rw [map_smul,map_mul,LinearMap.smul_apply,Module.End.mul_apply] at fix
    unfold w
    rw [map_smul]
    exact fix
  obtain ⟨a,ha⟩ := rowRestriction_column k p w
  rw [h] at ha
  exact Ideal.mem_span_singleton'.mpr ⟨a,ha.symm⟩

def firstMap : firstImage k p →ₗ[k] space k (tail p) :=
  ((rowRestriction k p).comp (firstImage k p).subtype).codRestrict
    ((space k (tail p)).restrictScalars k) (rowRestriction_mem k p)

theorem firstMap_places (a : k[G]) (x : firstImage k p) :
    firstMap k p (actOnFirst k p a x) = a • firstMap k p x :=
  Subtype.ext (rowRestriction_places k p a x.val)

theorem firstMap_injective : Function.Injective (firstMap k p) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x h
  exact Subtype.ext (rowRestriction_faithful k p (firstImage_fixed k p x) (congrArg Subtype.val h))

theorem firstMap_surjective : Function.Surjective (firstMap k p) := by
  obtain ⟨v,hv⟩ : ∃ v, (E) v ≠ 0 := by
    by_contra! h
    exact joint_ne_zero_tail k p (by rw [joint,show (E) = 0 from LinearMap.ext h,zero_mul])
  let x : firstImage k p := ⟨(E) v,v,rfl⟩
  have hn : firstMap k p x ≠ 0 := fun h =>
    hv (congrArg Subtype.val (firstMap_injective k p (h.trans (map_zero _).symm)))
  intro y
  obtain ⟨a,ha⟩ := (isSimpleModule_iff_toSpanSingleton_surjective.mp
    (simple_space k (tail p))).2 _ hn y
  exact ⟨actOnFirst k p a x,(firstMap_places k p a x).trans ha⟩

/-- The first multiplicity space, with its full place action. -/
def firstOccurrenceEquiv : firstImage k p ≃ₗ[k] space k (tail p) :=
  LinearEquiv.ofBijective (firstMap k p) ⟨firstMap_injective k p,firstMap_surjective k p⟩

theorem firstOccurrenceEquiv_places (a : k[G]) (x : firstImage k p) :
    firstOccurrenceEquiv k p (actOnFirst k p a x) = a • firstOccurrenceEquiv k p x :=
  firstMap_places k p a x

theorem finrank_firstImage :
    Module.finrank k (firstImage k p) = Module.finrank k (space k (tail p)) :=
  (firstOccurrenceEquiv k p).finrank_eq

end CatLib.Specht
