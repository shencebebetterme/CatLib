/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:24:45 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pointed.Stokes
public import CatLib.TwoCategory.StateSum.TenJ.Face

/-! # Pairing boundary occurrences of closed chains

Each 4-simplex has five distinct positions in the traversal order of
Douglas–Reutter, Definition 3.3.8. Closedness identifies the multiplicity
of every ordered tetrahedron in the two signed lists. Matching the
fibres separately retains all occurrences, including repeated simplices.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum.Incidence
open scoped Classical
variable {V : Type*}

/-- A position consists of a simplex occurrence and its local 10j slot. -/
abbrev Place (C : Chain V) := Σ _ : Fin C.length, TenJ.Slot

/-- Ordered boundary tuple and its sign in traversal order. -/
def signed {C : Chain V} (j : Place C) : Tet V × Bool :=
  let c := C.get j.1
  if c.pos then TenJ.slots (tetra c 4,true) (tetra c 2,true) (tetra c 0,true)
    (tetra c 3,false) (tetra c 1,false) j.2
  else TenJ.slots (tetra c 1,true) (tetra c 3,true) (tetra c 0,false)
    (tetra c 2,false) (tetra c 4,false) j.2

/-- Occurrences carrying a fixed sign. -/
abbrev Half (C : Chain V) (b : Bool) := {j : Place C // (signed (C:=C) j).2 = b}

private theorem local_count (C : Chain V) (i : Fin C.length) (b : Bool) (t : Tet V) :
    (∑ s : TenJ.Slot, if (signed (C:=C) ⟨i,s⟩).2 = b ∧
      (signed (C:=C) ⟨i,s⟩).1 = t then 1 else 0) = (faces (C.get i) b).count t := by
  have e : (Finset.univ : Finset TenJ.Slot) =
      {.one,.two,.three,.four,.five} := by decide
  rw [e]
  simp only [signed]
  generalize C.get i = c
  cases b <;> cases h : c.pos <;>
    simp [-Finset.sum_boole, h, TenJ.slots, faces, List.count_cons] <;> ac_rfl

private theorem boundary_count (C : Chain V) (b : Bool) (t : Tet V) :
    (∑ i : Fin C.length, (faces (C.get i) b).count t) = (boundary C b).count t := by
  induction C with
  | nil => simp [boundary]
  | cons c C ih =>
    change (∑ i : Fin (C.length+1), (faces ((c :: C).get i) b).count t) = _
    rw [Fin.sum_univ_succ]
    change (faces c b).count t + (∑ i : Fin C.length, (faces (C.get i) b).count t) = _
    rw [ih]
    simp only [boundary, List.flatMap_cons, List.count_append]

/-- Each signed fibre counts the same occurrences as the corresponding
ordered boundary list, independently of the order of traversal. -/
theorem cardinal (C : Chain V) (b : Bool) (t : Tet V) :
    Fintype.card {i : Half C b // (signed (C:=C) i.val).1 = t} = (boundary C b).count t := by
  rw [Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
    (fun j : Place C => (signed (C:=C) j).2 = b)
    (fun j => (signed (C:=C) j).1 = t)), Fintype.card_subtype]
  rw [← Nat.cast_id (Finset.card _), Finset.natCast_card_filter, Fintype.sum_sigma]
  exact (Finset.sum_congr rfl fun i _ => local_count C i b t).trans (boundary_count C b t)

/-- Closedness equates multiplicities in the fibre of a fixed tuple. -/
def fibres {C : Chain V} (h : Closed C) (t : Tet V) :
    {i : Half C false // (signed (C:=C) i.val).1 = t} ≃
    {i : Half C true // (signed (C:=C) i.val).1 = t} :=
  Fintype.equivOfCardEq (by
    rw [cardinal, cardinal]
    exact (List.Perm.count_eq h t).symm)

/-- Pair each negative slot with a positive slot carrying exactly its tuple. -/
def pairing {C : Chain V} (h : Closed C) : Half C false ≃ Half C true :=
  Equiv.ofFiberEquiv (f := fun i => (signed (C:=C) i.val).1)
    (g := fun i => (signed (C:=C) i.val).1) (fibres h)

theorem paired {C : Chain V} (h : Closed C) (i : Half C false) :
    (signed (C:=C) (pairing h i).val).1 = (signed (C:=C) i.val).1 :=
  Equiv.ofFiberEquiv_map (f := fun i : Half C false => (signed (C:=C) i.val).1)
    (g := fun i : Half C true => (signed (C:=C) i.val).1) (fibres h) i

end CatLib.TwoCategory.StateSum.Incidence
