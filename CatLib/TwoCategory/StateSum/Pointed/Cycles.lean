/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:25:26 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pointed.Examples

/-! # Preservation of oriented tetrahedral boundaries

Fluxes with values in the free cyclic group detect the multiplicity of
each tetrahedron. A bistellar move has the same flux on the two sides
because the six facets of a 5-simplex form an oriented cycle. This
preserves the entire signed boundary, even on a nonclosed input.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open scoped Classical
variable {V W A : Type*} [CommGroup A] {C D : Chain V}

/-- A vertex function sends ordered cells to ordered cells with unchanged sign. -/
def Cell.mapVertices (u : V → W) (c : Cell V) : Cell W := ⟨u ∘ c.v, c.pos⟩

/-- Either boundary list commutes with every substitution of vertex labels. -/
theorem boundary_map (u : V → W) (C : Chain V) (p : Bool) :
    boundary (C.map (Cell.mapVertices u)) p =
      (boundary C p).map (fun t => u ∘ t) := by
  unfold boundary
  induction C with
  | nil => rfl
  | cons c C ih =>
    rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, List.map_append, ih]
    congr 1
    cases c with
    | mk v b => cases b <;> cases p <;> rfl

/-- Identifying vertices preserves cancellation with multiplicities. -/
theorem Closed.mapVertices (h : Closed C) (u : V → W) :
    Closed (C.map (Cell.mapVertices u)) := by
  rw [Closed, boundary_map, boundary_map]
  exact List.Perm.map _ h

/-- An injective relabelling also reflects closedness. -/
theorem closed_rename_iff (i : V ↪ W) (C : Chain V) :
    Closed (C.map (rename i)) ↔ Closed C := by
  change Closed (C.map (Cell.mapVertices i)) ↔ _
  rw [Closed, boundary_map, boundary_map]
  exact List.map_perm_map_iff (fun _ _ e => funext fun j => i.injective (congrFun e j))

theorem Closed.rename (h : Closed C) (i : V ↪ W) : Closed (C.map (rename i)) :=
  (closed_rename_iff i C).mpr h

/-- Two copies of the same ordered simplex carrying opposite signs form a cycle. -/
theorem closed_double (v : Fin 5 → V) (p : Bool) :
    Closed ([⟨v,p⟩,⟨v,!p⟩] : Chain V) := by
  unfold Closed boundary
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  cases p <;> exact List.perm_append_comm

/-- The whole positive cluster is the image of the fundamental sphere cycle. -/
theorem closed_full_cluster (u : Fin 6 → V) : Closed (cluster u true Finset.univ) := by
  have e := Sphere.closed.mapVertices u
  unfold sphere cluster at e
  rw [List.map_map] at e
  exact e

/-- A delta function into the multiplicatively written integers counts
the appearances of a single ordered tetrahedron. -/
def incidence (t s : Tet V) : Multiplicative ℤ :=
  if s = t then Multiplicative.ofAdd 1 else 1

theorem prod_incidence (t : Tet V) (l : List (Tet V)) :
    Multiplicative.toAdd (l.map (incidence t)).prod = (l.count t : ℤ) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases h : a = t
    · subst a
      simp [incidence, ih, add_comm]
    · simp [incidence, ih, h]

/-- Testing products against the free cyclic group detects list permutation. -/
theorem perm_iff_products (l r : List (Tet V)) :
    l.Perm r ↔ ∀ F : Tet V → Multiplicative ℤ, (l.map F).prod = (r.map F).prod := by
  refine ⟨fun e F => (e.map F).prod_eq, ?_⟩
  intro e
  apply List.perm_iff_count.mpr
  intro t
  have q := congrArg Multiplicative.toAdd (e (incidence t))
  rw [prod_incidence, prod_incidence] at q
  exact_mod_cast q

/-- A chain is a cycle precisely when its integer-valued flux is trivial. -/
theorem closed_iff_flux (C : Chain V) :
    Closed C ↔ ∀ F : Tet V → Multiplicative ℤ, flux F C = 1 := by
  rw [Closed, perm_iff_products]
  simp only [flux, div_eq_one]

theorem flux_append (F : Tet V → A) (C D : Chain V) :
    flux F (C ++ D) = flux F C * flux F D := by
  simp only [flux, boundary, List.flatMap_append, List.map_append, List.prod_append,
    mul_div_mul_comm]

theorem flux_product (F : Tet V → A) (C : Chain V) :
    flux F C = (C.map fun c => orient c.pos (differential F c)).prod := by
  induction C with
  | nil => simp [flux,boundary]
  | cons c C ih => rw [flux_cons, ih, List.map_cons, List.prod_cons]

theorem flux_cluster (F : Tet V → A) (u : Fin 6 → V) (p : Bool) (S : Finset (Fin 6)) :
    flux F (cluster u p S) = ∏ i ∈ S, orient (sign p i) (differential F (facet u p i)) := by
  rw [flux_product, cluster, List.map_map, Finset.prod_map_toList]
  rfl

theorem flux_reverse (F : Tet V → A) (u : Fin 6 → V) (p : Bool) (S : Finset (Fin 6)) :
    flux F (cluster u (!p) S) = (flux F (cluster u p S))⁻¹ := by
  rw [flux_cluster, flux_cluster, ← Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have e : sign (!p) i = !(sign p i) := by unfold sign; split <;> rfl
  rw [e,orient_not]
  rfl

/-- The two sides of a facet replacement have the same oriented boundary
flux for every assignment of values to tetrahedra. -/
theorem flux_complement (F : Tet V → A) (u : Fin 6 → V) (p : Bool) (S : Finset (Fin 6)) :
    flux F (cluster u p S) = flux F (cluster u (!p) Sᶜ) := by
  rw [flux_reverse, ← mul_eq_one_iff_eq_inv, flux_cluster, flux_cluster,
    Finset.prod_mul_prod_compl, ← flux_cluster]
  cases p with
  | true => exact (closed_full_cluster u).flux_one F
  | false =>
    rw [show false = !true from rfl, flux_reverse, (closed_full_cluster u).flux_one, inv_one]

/-- Every sequence of ordered bistellar moves preserves every boundary flux. -/
theorem Bistellar.flux_eq (h : Bistellar C D) (F : Tet V → A) : flux F C = flux F D := by
  induction h with
  | perm e => rw [flux_product, flux_product]; exact (e.map _).prod_eq
  | move _ P Q s p =>
    unfold Patch.region Patch.ball
    rw [flux_append, flux_append, s, p, flux_complement F _ P.pos P.side]
  | symm _ ih => exact ih.symm
  | trans _ _ a b => exact a.trans b

/-- Signed tetrahedral multiplicities agree before and after any move. -/
theorem Bistellar.boundary_perm (h : Bistellar C D) :
    (boundary C true ++ boundary D false).Perm (boundary D true ++ boundary C false) := by
  apply (perm_iff_products _ _).mpr
  intro F
  rw [List.map_append, List.map_append, List.prod_append, List.prod_append]
  exact div_eq_div_iff_mul_eq_mul.mp (h.flux_eq F)

/-- Closedness is invariant under the generated bistellar equivalence. -/
theorem Bistellar.closed_iff (h : Bistellar C D) : Closed C ↔ Closed D := by
  rw [closed_iff_flux, closed_iff_flux]
  exact forall_congr' fun F => by rw [h.flux_eq F]

section Presentations
universe u
variable {X Y : Type u} [Fintype X] [Fintype Y] {L R : Chain X}

/-- A closed starting chain and a move sequence suffice to identify the
two resulting classes. Closedness at the other end follows from the moves. -/
theorem Bistellar.presentation_eq (h : Bistellar L R) (hc : Closed L) :
    Quot.mk Presentation.Step ⟨X,L,hc⟩ =
      Quot.mk Presentation.Step ⟨X,R,h.closed_iff.mp hc⟩ :=
  Quot.sound (.move hc (h.closed_iff.mp hc) h)

/-- Injective relabelling gives the same presentation class, without
requiring a separate cycle witness on the enlarged vertex pool. -/
theorem Closed.rename_presentation_eq (h : Closed L) (i : X ↪ Y) :
    Quot.mk Presentation.Step ⟨X,L,h⟩ =
      Quot.mk Presentation.Step ⟨Y,L.map (StateSum.rename i),h.rename i⟩ :=
  Quot.sound (.embed i h (h.rename i))

end Presentations
end CatLib.TwoCategory.StateSum
