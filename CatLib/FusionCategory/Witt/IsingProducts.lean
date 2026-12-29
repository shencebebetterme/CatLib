/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:18:39 +08:00
-/
module

public import CatLib.FusionCategory.Witt.IsingDimension

/-! # Products of arbitrary Ising models

Each factor carries a unique odd index relative to the chosen field
comparison. The sum modulo sixteen detects Witt equivalence. Its vanishing
and its parity determine the rank after complete condensation.
-/

@[expose] public section
noncomputable section
namespace CatLib.Witt
open CategoryTheory Signature.Pointed
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {X : Model k}

namespace Model.IsIsingType

/-- The indexing charge is taken on the complex representative. -/
def charge (h : X.IsIsingType) : Ising.Charge := h.unique_representative.exists.choose

theorem class_charge (h : X.IsIsingType) :
    classOf X = classOf (isingModelOver k h.charge) :=
  h.unique_representative.exists.choose_spec

theorem field_class (h : X.IsIsingType) :
    fieldComparison k (classOf X) = classOf h.charge.model := by
  rw [h.class_charge,isingModelOver_class]

end Model.IsIsingType

/-- An actual Ising generator of the kernel, with index one. -/
def isingGeneratorOver (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] : Model k :=
  isingModelOver k (Ising.indexed 1 (by decide))

theorem isingGeneratorOver_type (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] :
    (isingGeneratorOver k).IsIsingType :=
  isingModelOver_type k _

@[simp] theorem isingGeneratorOver_class (k : Type*) [Field k] [IsAlgClosed k] [CharZero k] :
    fieldComparison k (classOf (isingGeneratorOver k)) = classOf Ising.model := by
  rw [isingGeneratorOver,isingModelOver_class,Ising.indexed_class,one_smul]

theorem ising_indexed_class (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]
    (n : ℤ) (h : Odd n) :
    classOf (isingModelOver k (Ising.indexed n h)) = n • classOf (isingGeneratorOver k) := by
  apply (fieldComparison k).injective
  rw [map_zsmul,isingModelOver_class,Ising.indexed_class,isingGeneratorOver_class]

namespace IsingProduct

def Letters (L : List (Model k)) : Prop := ∀ X ∈ L, X.IsIsingType

namespace Letters
variable {L M : List (Model k)}

def charges (l : Letters L) : List Ising.Charge :=
  L.attach.map fun x => (l x.val x.property).charge

@[simp] theorem charges_length (l : Letters L) : l.charges.length = L.length := by
  simp [charges]

/-- The ordinary class transfers to the product with the indicated charges. -/
theorem field_class (l : Letters L) :
    fieldComparison k (classOf (Model.tensorList L)) =
      classOf (Model.tensorList (l.charges.map Ising.Charge.model)) := by
  rw [Model.tensorList_class,Model.tensorList_class,map_list_sum,List.map_map,
    charges,List.map_map,List.map_map]
  congr 1
  rw [← List.attach_map_val (f:=fieldComparison k ∘ classOf)]
  exact List.map_congr_left (fun i _ => (l i.val i.property).field_class)

theorem class_eq (l : Letters L) :
    classOf (Model.tensorList L) =
      (isingCoordinatesOver k (l.charges.map Ising.Charge.wittIndex).sum).val := by
  apply (fieldComparison k).injective
  rw [l.field_class,isingCoordinatesOver_val,Ising.tensorList_class]

theorem mem (l : Letters L) : classOf (Model.tensorList L) ∈ isingSubgroup k := by
  rw [l.class_eq]
  exact (isingCoordinatesOver k _).property

theorem equal_iff (l : Letters L) (m : Letters M) :
    classOf (Model.tensorList L) = classOf (Model.tensorList M) ↔
      (l.charges.map Ising.Charge.wittIndex).sum =
      (m.charges.map Ising.Charge.wittIndex).sum := by
  rw [l.class_eq,m.class_eq,← Subtype.ext_iff,(isingCoordinatesOver k).injective.eq_iff]

theorem zero_iff (l : Letters L) :
    classOf (Model.tensorList L) = 0 ↔ (l.charges.map Ising.Charge.wittIndex).sum = 0 := by
  rw [l.class_eq]
  change (isingCoordinatesOver k _).val = (0 : isingSubgroup k).val ↔ _
  rw [← Subtype.ext_iff,EmbeddingLike.map_eq_zero_iff]

theorem pointed_iff (l : Letters L) :
    classOf (Model.tensorList L) ∈ pointedSubgroup k ↔ Even L.length := by
  rw [← AddSubgroup.mem_map_iff_mem (f:=(fieldComparison k).toAddMonoidHom)
    (fieldComparison k).injective,fieldComparison_pointed,AddEquiv.coe_toAddMonoidHom,
    l.field_class,Ising.tensorList_pointed_iff,l.charges_length]

theorem ising_iff (l : Letters L) :
    (∃! z, classOf (isingModelOver k z) = classOf (Model.tensorList L)) ↔ Odd L.length := by
  rw [existsUnique_isingModelOver_iff,l.pointed_iff,Nat.not_even_iff_odd]
  exact and_iff_right l.mem

theorem dimension (l : Letters L) :
    fusionGlobalFPDim (C:=(Model.tensorList L).C) k = 4 ^ L.length := by
  rw [Model.tensorList_dim]
  induction L with
  | nil => simp
  | cons X L ih =>
    rw [List.map_cons,List.prod_cons,(l X (by simp)).1,ih (fun Y m =>
      l Y (List.mem_cons_of_mem _ m)),List.length_cons,pow_succ,mul_comm]

/-- Products of two or more Ising categories are never anisotropic. -/
theorem anisotropic_iff (l : Letters L) :
    IsCompletelyAnisotropic k (Model.tensorList L).C ↔ L.length ≤ 1 := by
  constructor
  · intro a
    have d := (ising_anisotropic_iff (X:=Model.tensorList L) l.mem).mp a
    rw [l.dimension] at d
    by_contra! h
    have lo : (4 : ℝ) ^ 2 ≤ 4 ^ L.length :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    split at d <;> linarith
  intro h
  rcases L with _ | ⟨X,_ | ⟨Y,L⟩⟩
  · exact anisotropic_of_lt_four (k:=k) (X:=Model.tensorList []) (by rw [l.dimension]; norm_num)
  · apply anisotropic_of_lt_eight_of_ne_zero (X:=Model.tensorList [X])
      (by rw [l.dimension]; norm_num)
    intro z
    have t : Even [X].length := l.pointed_iff.mp (by rw [z];exact AddSubgroup.zero_mem _)
    exact (by decide : ¬ Even 1) t
  simp at h

/-- Any complete sequence of condensations ends in rank one, four or three,
according to the index sum and parity of the word. -/
theorem reduction_rank (l : Letters L) (r : Reduces (Model.tensorList L) X)
    (a : IsCompletelyAnisotropic k X.C) :
    Nat.card (SimpleClass X.C) = if (l.charges.map Ising.Charge.wittIndex).sum = 0 then 1
      else if Even L.length then 4 else 3 := by
  have h := ising_anisotropic_rank (X:=X) (r.class_eq ▸ l.mem) a
  simpa only [← r.class_eq,l.zero_iff,l.pointed_iff] using h

end Letters
end IsingProduct
end CatLib.Witt
