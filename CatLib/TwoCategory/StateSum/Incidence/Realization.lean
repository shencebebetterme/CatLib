/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:25:52 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Incidence.Labels
public import CatLib.TwoCategory.StateSum.Pointed.Pairing
public import CatLib.TwoCategory.StateSum.Pointed.Examples
public import CatLib.TwoCategory.StateSum.TenJ.Expansion

/-! # From a closed ordered presentation to the Douglas–Reutter sum

The incidences of the 2-skeleton come from actual vertex tuples. The
pairing matches opposite signed boundary occurrences by fibre. When
each ordered tetrahedron occurs once per sign, the matching is unique.
On singular chains the construction uses a chosen matching and makes
no assertion of independence from that choice.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum.Incidence
open scoped Classical
variable {V : Type*} {C : Chain V}

def occurrence (C : Chain V) (j : Place C) :=
  (top (C.get_mem j.1)).face (C.get j.1).pos j.2

theorem ordered (C : Chain V) (j : Place C) :
    (tuple (occurrence C j).1,(occurrence C j).2) = signed (C := C) j := by
  rcases j with ⟨i,s⟩
  unfold occurrence signed
  dsimp only
  generalize_proofs m
  generalize C.get i = c at *
  cases c with
  | mk v b =>
    cases b <;> cases s <;> apply Prod.ext
    all_goals first | rfl | (funext l; fin_cases l <;> rfl)

variable (h : Closed C)

theorem match_wall (i : Half C false) :
    (occurrence C (pairing h i).val).1 = (occurrence C i.val).1 := by
  apply wall_ext (coherent_face _ _) (coherent_face _ _)
  exact (congrArg Prod.fst (ordered C _)).trans
    ((paired h i).trans (congrArg Prod.fst (ordered C _)).symm)

/-- If the positive boundary list has no repeated tuples, any
sign-reversing pairing preserving the vertices must give this one. -/
theorem pairing_unique (single : ∀ t, (boundary C true).count t ≤ 1)
    (p : Half C false → Half C true)
    (e : ∀ j, (signed (C:=C) (p j).val).1 = (signed (C:=C) j.val).1) :
    p = pairing h := by
  funext j
  let t := (signed (C:=C) j.val).1
  have a := Fintype.card_le_one_iff.mp ((cardinal C true t).le.trans (single t))
  exact congrArg Subtype.val (a ⟨p j,e j⟩ ⟨pairing h j,paired h j⟩)

def split (C : Chain V) : Place C ≃ Half C true ⊕ Half C false :=
  (Equiv.sumCompl (fun j : Place C => (signed (C:=C) j).2 = true)).symm.trans
    (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight (by simp)))

def incidence : Place C ≃ Half C true ⊕ Half C true :=
  (split C).trans (Equiv.sumCongr (Equiv.refl _) (pairing h))

theorem match_face (j : Place C) :
    Sum.elim (fun i : Half C true => ((occurrence C i.val).1,true))
      (fun i : Half C true => ((occurrence C i.val).1,false)) (incidence h j) =
      occurrence C j := by
  obtain ⟨i,rfl⟩ := (split C).symm.surjective j
  unfold incidence
  rw [Equiv.trans_apply,Equiv.apply_symm_apply]
  cases i with
  | inl i =>
    change ((occurrence C i.val).1,true) = occurrence C i.val
    exact Prod.ext rfl (i.property.symm.trans (congrArg Prod.snd (ordered C _)).symm)
  | inr i =>
    change ((occurrence C (pairing h i).val).1,false) = occurrence C i.val
    exact Prod.ext (match_wall h i)
      (i.property.symm.trans (congrArg Prod.snd (ordered C _)).symm)

/-- The ordered chain supplies all incidences and the active vertex count. -/
def geometry [Fintype V] : TenJ.Geometry (Flag C) (Half C true) (Fin C.length) where
  vertices := Fintype.card (Active C)
  tetra i := (occurrence C i.val).1
  simplex i := top (C.get_mem i)
  pos i := (C.get i).pos
  incidence := incidence h
  matchesFace := match_face h

/-- The total number of tetrahedral pairings is forced by the top cells. -/
theorem slots_count (C : Chain V) (h : Closed C) :
    C.length * 5 = Fintype.card (Half C true) * 2 := by
  have e : Fintype.card TenJ.Slot = 5 := by decide
  simpa [Place,e,Fintype.card_sigma,two_mul,mul_two] using
    Fintype.card_congr (incidence h)

theorem sphere_counts :
    (geometry Sphere.closed).vertices = 6 ∧ sphere.length = 6 ∧
    Fintype.card (Half sphere true) = 15 := by
  have len : sphere.length = 6 := by simp [sphere,cluster]
  have act : ∀ i : Fin 6, Edge sphere i i := fun i => edge_full ⟨i,rfl⟩ ⟨i,rfl⟩
  refine ⟨?_,len,?_⟩
  · change Fintype.card (Active sphere) = _
    rw [Fintype.card_congr (Equiv.subtypeUnivEquiv act), Fintype.card_fin]
  · have c := slots_count sphere Sphere.closed
    omega

open CategoryTheory Bicategory Gray
universe w v u t
variable (k : Type t) [Field k] [IsAlgClosed k] [CharZero k]
    {B : Type u} [Bicategory.{w,v} B] [Strict B] [∀ X Y : B, Abelian (X ⟶ Y)]
    [∀ X Y : B, Linear k (X ⟶ Y)] [FinitePresemisimple k B]
    {G : MonoidStructure B} [SimpleObject G.unit] (S : Surface G) (lin : TensorLinear k G)

/-- Compute a normalized categorical sum from a presentation alone.
Only the pointed invariant has been descended to the move quotient. -/
def evaluate (X : Presentation) : k := (geometry X.closed).partition k S lin

end CatLib.TwoCategory.StateSum.Incidence
