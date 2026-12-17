/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:14:20 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pointed.Boundary
public import CatLib.TwoCategory.Structural.Rigidity.Restriction

/-! # Folded interfaces and subgroup constraints

The wall condition is a monoidal gauge between the two restrictions
to the common subgroup. It cancels the ratio of the two bulk
amplitudes. A signed list of incident tetrahedra specifies its
coupling to the boundary state spaces. Compare Wang–Li–Hu–Wan,
*Gapped Boundary Theory of the Twisted Gauge Theory Model of
Three-Dimensional Topological Orders*, equation (3.11)
(https://arxiv.org/abs/1807.11083). Their boundary cochain is
`α = j⁻¹` when `fourCoboundary j` is the restricted bulk cocycle.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open Pointed.Pentagon
open scoped Classical
variable {G H V I k : Type*} [Group G] [Group H] [Field k]
    (M : Model G kˣ) (N : Model H kˣ)

def first (S : Subgroup (G × H)) := (MonoidHom.fst G H).comp S.subtype
def second (S : Subgroup (G × H)) := (MonoidHom.snd G H).comp S.subtype

/-- Folding the second bulk reverses the sign of its action. The
condition on the cochain is `π|S = ρ|S · δj`. -/
abbrev Wall (S : Subgroup (G × H)) :=
  Gauge (Structural.Rigidity.restrict (first S) M)
    (Structural.Rigidity.restrict (second S) N) (MonoidHom.id S)

universe u
theorem wall_iff {G H k : Type u} [Group G] [Group H] [Field k]
    (M : Model G kˣ) (N : Model H kˣ) (S : Subgroup (G × H)) :
    Nonempty (Wall M N S) ↔
      Structural.Rigidity.restriction kˣ (first S) M.cocycle.cohomologyClass =
      Structural.Rigidity.restriction kˣ (second S) N.cocycle.cohomologyClass := by
  rw [Structural.Rigidity.restriction_apply, Structural.Rigidity.restriction_apply]
  exact fixed_iff _ _

variable {M N} {S : Subgroup (G × H)}

theorem amplitude_push (M : Model G kˣ) (p : H →* G) (C : Chain V) (g : FieldData V H) :
    amplitude (Structural.Rigidity.restrict p M) C g = amplitude M C (push p g) := rfl

/-- The exact local inflow identity, before summing over fields. -/
theorem inflow (W : Wall M N S) {C : Chain V} {g : FieldData V S} (h : Flat C g) :
    amplitude M C (push (first S) g) / amplitude N C (push (second S) g) =
      flux (holonomy W.iso.scalar g) C := by
  rw [div_eq_iff_eq_mul,mul_comm]
  exact gauge_stokes W h

/-- The on-wall bulk ratio is one for a closed fundamental cycle. -/
theorem bulk_match (W : Wall M N S) {C : Chain V} (t : Closed C)
    {g : FieldData V S} (h : Flat C g) :
    amplitude M C (push (first S) g) = amplitude N C (push (second S) g) :=
  div_eq_one.mp ((inflow W h).trans (t.flux_one _))

/-- An oriented tetrahedron in the interface, specified by its
three consecutive boundary edge slots. -/
structure Slot (I : Type*) where
  a : I
  b : I
  c : I
  pos : Bool

/-- Inverse boundary action of a three-cochain. -/
def counterterm (j : G → G → G → kˣ) (T : List (Slot I)) (a : I → G) : kˣ :=
  ((T.map fun t => orient t.pos (j (a t.a) (a t.b) (a t.c))).prod)⁻¹

def boundarySlots (C : Chain V) : List (Slot (V × V)) :=
  let slot (b : Bool) (t : Tet V) : Slot (V × V) :=
    ⟨(t 0,t 1),(t 1,t 2),(t 2,t 3),b⟩
  (boundary C true).map (slot true) ++ (boundary C false).map (slot false)

omit [Group G] in
/-- Cancellation on the simplicial boundary of an arbitrary region. -/
theorem counterterm_boundary (j : G → G → G → kˣ) (C : Chain V) (g : FieldData V G) :
    counterterm j (boundarySlots C) (Function.uncurry g) = (flux (holonomy j g) C)⁻¹ := by
  have e (L : List (Tet V)) :
      (L.map (fun t => (holonomy j g t)⁻¹)).prod = (L.map (holonomy j g)).prod⁻¹ := by
    induction L with
    | nil => simp
    | cons t l ih => rw [List.map_cons,List.prod_cons,List.map_cons,List.prod_cons,ih,mul_inv]
  simp only [counterterm,boundarySlots,List.map_append,List.prod_append,List.map_map,
    Function.comp_def,orient, Bool.false_eq_true, ↓reduceIte,flux,div_eq_mul_inv]
  rw [← e]
  rfl

theorem wall_cancellation (W : Wall M N S) {C : Chain V} {g : FieldData V S} (h : Flat C g) :
    amplitude M C (push (first S) g) *
      counterterm W.iso.scalar (boundarySlots C) (Function.uncurry g) =
        amplitude N C (push (second S) g) := by
  rw [counterterm_boundary,← inflow W h,inv_div,mul_div_cancel]

theorem subgroup_cancellation {S : Subgroup G} (t : Trivialization M.scalar S)
    {C : Chain V} {g : FieldData V S} (h : Flat C g) :
    amplitude M C (push S.subtype g) * counterterm t.j (boundarySlots C) (Function.uncurry g) = 1 := by
  rw [subgroup_stokes t h,counterterm_boundary,mul_inv_cancel]

/-- Restrict to pairs of labels in the subgroup on each edge and
weight them by the inverse action on the signed interface tetrahedra.
This kernel may relate two different gauge groups. -/
def kernel (W : Wall M N S) (T : List (Slot I)) (a : I → G) (b : I → H) : k :=
  if h : ∀ i, (a i,b i) ∈ S then
    (counterterm W.iso.scalar T (fun i => ⟨_,h i⟩)).val else 0

theorem kernel_on (W : Wall M N S) (T : List (Slot I)) (a : I → S) :
    kernel W T (first S ∘ a) (second S ∘ a) = (counterterm W.iso.scalar T a).val := by
  unfold kernel
  split
  · rfl
  · next h => exact (h fun i => (a i).property).elim

variable [Fintype G] [Fintype H] [Fintype I] [Fintype V]

/-- The defect partition sum with a specified matching of edge slots.
Normalization is left outside the boundary contraction. -/
def defect (W : Wall M N S) (T : List (Slot I))
    (C D : Chain V) (p q : I → V × V) : k :=
  interface M N C D p q (kernel W T)

def subgroup (C : Chain V) (p : I → V × V) {S : Subgroup G}
    (t : Trivialization M.scalar S) (T : List (Slot I)) : k :=
  ∑ a : I → S, (counterterm t.j T a).val * wave M C p (S.subtype ∘ a)

end CatLib.TwoCategory.StateSum
