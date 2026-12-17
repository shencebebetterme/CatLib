/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:35:14 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Incidence.Realization
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Data.Finset.Sort

/-! # Ordered triangulations in Mathlib's simplicial complexes

Take the downward closure of the 4-simplices. If the cells are
strictly increasing, the complex determines their vertex tuples.
For an oriented closed pseudomanifold, the two signed boundary
lists enumerate its tetrahedra without repetitions. This suffices
for closure and a unique pairing of the 10j slots.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open scoped Classical
open Pointed.Pentagon
variable {V : Type*}

/-- Generate the abstract faces, with the empty face excluded. -/
def support (C : Chain V) : PreAbstractSimplicialComplex V where
  faces := {s | s.Nonempty ∧ ∃ c ∈ C, ∀ x ∈ s, ∃ i, c.v i = x}
  isRelLowerSet_faces := by
    rintro s ⟨hs,c,hc,e⟩
    exact ⟨hs,fun _ i h => ⟨h,c,hc,fun x hx => e x (i hx)⟩⟩

theorem edge_iff_face (C : Chain V) (x y : V) :
    Edge C x y ↔ ({x,y} : Finset V) ∈ support C := by
  constructor
  · rintro ⟨c,hc,i,j,rfl,rfl⟩
    refine ⟨by simp,c,hc,?_⟩
    intro z hz
    simp at hz
    rcases hz with rfl | rfl
    · exact ⟨_,rfl⟩
    · exact ⟨_,rfl⟩
  · rintro ⟨_,c,hc,h⟩
    obtain ⟨i,hi⟩ := h x (by simp)
    obtain ⟨j,hj⟩ := h y (by simp)
    exact ⟨c,hc,i,j,hi,hj⟩

private theorem single {C : Chain V} (h : (boundary C true).Nodup) :
    ∀ t, (boundary C true).count t ≤ 1 :=
  List.nodup_iff_count_le_one.mp h

variable [LinearOrder V]

/-- A five-vertex face determines a unique increasing vertex tuple. -/
theorem top_iff {C : Chain V} (ord : ∀ c ∈ C, StrictMono c.v)
    {a : Fin 5 → V} (ha : StrictMono a) :
    Finset.univ.image a ∈ support C ↔ ∃ c ∈ C, c.v = a := by
  constructor
  · rintro ⟨_,c,hc,h⟩
    let s := Finset.univ.image c.v
    have e : s.card = 5 := by
      rw [Finset.card_image_of_injective _ (ord c hc).injective,Finset.card_univ]
      simp
    have t (i) : a i ∈ s := by
      obtain ⟨j,hj⟩ := h (a i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hj⟩
    exact ⟨c,hc,(Finset.orderEmbOfFin_unique e
      (fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)) (ord c hc)).trans
      (Finset.orderEmbOfFin_unique e t ha).symm⟩
  · rintro ⟨c,hc,rfl⟩
    refine ⟨Finset.univ_nonempty.image _,c,hc,?_⟩
    intro x hx
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hx
    exact ⟨i,hi⟩

/-- An oriented four-dimensional pseudomanifold presentation.
The codimension-one face condition is imposed separately at each sign.
Lower links may be singular and connectedness is not required. -/
structure Triangulation (K : PreAbstractSimplicialComplex V) where
  cells : Chain V
  generates : support cells = K
  ordered : ∀ c ∈ cells, StrictMono c.v
  distinct : (cells.map Cell.v).Nodup
  once : ∀ b, (boundary cells b).Nodup
  opposite : ∀ t, t ∈ boundary cells true ↔ t ∈ boundary cells false

namespace Triangulation
universe u
variable {K : PreAbstractSimplicialComplex V} (X : Triangulation K)

theorem closed : Closed X.cells :=
  (List.perm_ext_iff_of_nodup (X.once true) (X.once false)).mpr X.opposite

theorem unique_sewing (p : Incidence.Half X.cells false → Incidence.Half X.cells true)
    (e : ∀ j, (Incidence.signed (C:=X.cells) (p j).val).1 =
      (Incidence.signed (C:=X.cells) j.val).1) :
    p = Incidence.pairing X.closed :=
  Incidence.pairing_unique X.closed (single (X.once true)) p e

theorem top {a : Fin 5 → V} (ha : StrictMono a) :
    Finset.univ.image a ∈ K ↔ ∃ c ∈ X.cells, c.v = a := by
  simpa only [X.generates] using top_iff X.ordered ha

variable (Y : Triangulation K)

/-- Two lists giving the same orientation of the same complex. -/
def Compatible : Prop :=
  ∀ c ∈ X.cells, ∀ d ∈ Y.cells, c.v = d.v → c.pos = d.pos

theorem perm (h : X.Compatible Y) : X.cells.Perm Y.cells := by
  apply (List.perm_ext_iff_of_nodup (List.Nodup.of_map _ X.distinct)
    (List.Nodup.of_map _ Y.distinct)).mpr
  intro c
  constructor
  · intro hc
    have a := X.ordered c hc
    obtain ⟨d,hd,e⟩ := (Y.top a).mp ((X.top a).mpr ⟨_,hc,rfl⟩)
    have t := h c hc d hd e.symm
    cases c
    cases d
    simp only at e t
    subst_vars
    exact hd
  · intro hc
    have a := Y.ordered c hc
    obtain ⟨d,hd,e⟩ := (X.top a).mp ((Y.top a).mpr ⟨_,hc,rfl⟩)
    have t := h d hd c hc e
    cases c
    cases d
    simp only at e t
    subst_vars
    exact hd

variable [Fintype V]

def presentation : Presentation := ⟨V,X.cells,X.closed⟩

theorem class_eq (h : X.Compatible Y) :
    Quot.mk Presentation.Step X.presentation = Quot.mk Presentation.Step Y.presentation :=
  Quot.sound (.move X.closed Y.closed (.perm (X.perm Y h)))

theorem value_eq (h : X.Compatible Y) {G k : Type*} [Group G] [Fintype G] [Field k]
    (M : Model G kˣ) : Z M X.cells = Z M Y.cells := Z_perm M (X.perm Y h)

/-- Every compatible enumeration gives the same pointed sum for
a specified cohomology class and hence also across changes of cocycle. -/
theorem cohomology_eq (h : X.Compatible Y) {G k : Type u} [Group G] [Fintype G]
    [Field k] [CharZero k] (a : groupCohomology (trivialAssociatorCoefficients G kˣ) 4) :
    Presentation.ofClass G k a (Quot.mk _ X.presentation) =
      Presentation.ofClass G k a (Quot.mk _ Y.presentation) :=
  congrArg (Presentation.ofClass G k a) (X.class_eq Y h)

end Triangulation
end CatLib.TwoCategory.StateSum
