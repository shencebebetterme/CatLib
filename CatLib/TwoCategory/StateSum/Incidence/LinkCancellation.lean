/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:16:16 +08:00
-/
module

public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Fintype.Powerset

/-! # Cancellation of changes of representatives

Douglas–Reutter, proof of Lemma 4.1.5. After the local expansions,
the total multiplicity of a factor is determined by the numbers of
cofaces of the corresponding simplex. The three identities used here
are the Euler characteristics of the links of edges, triangles and
tetrahedra. No choice of orientation enters this part of the proof.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum.Incidence
open scoped Classical

variable {E F T P I J A : Type*} [CommGroup A]

/-- Incidences of dimensions one through four. -/
structure FaceRelations (E F T P : Type*) where
  ef : E → F → Prop
  et : E → T → Prop
  ep : E → P → Prop
  ft : F → T → Prop
  fp : F → P → Prop
  tp : T → P → Prop

/-- Number of cofaces of a prescribed type. -/
def cofaceCount [Fintype J] (r : I → J → Prop) (i : I) : ℕ :=
  (Finset.univ.filter (r i)).card

/-- Product over the incident lower-dimensional faces. -/
def subfaceProd [Fintype I] (r : I → J → Prop) (a : I → A) (j : J) : A :=
  ∏ i with r i j, a i

private theorem mem_incident [Fintype I] (r : I → J → Prop) (i : I) (j : J) :
    i ∈ Finset.univ.filter (fun i => r i j) ↔ r i j := by simp

/-- Count a lower face once for every higher face containing it. -/
theorem prod_subfaceProd [Fintype I] [Fintype J] (r : I → J → Prop) (a : I → A) :
    ∏ j, subfaceProd r a j = ∏ i, a i ^ cofaceCount r i := by
  simp only [subfaceProd, Finset.prod_filter]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Finset.prod_filter (r i) (fun _ => a i), Finset.prod_const]
  rfl

namespace FaceRelations

variable [Fintype E] [Fintype F] [Fintype T] [Fintype P] (R : FaceRelations E F T P)

/-- The numerical consequences of the three spherical link conditions. -/
structure LinkCounts : Prop where
  edge (e : E) : cofaceCount R.ef e + cofaceCount R.ep e = 2 + cofaceCount R.et e
  triangle (f : F) : cofaceCount R.ft f = cofaceCount R.fp f
  tetra (t : T) : cofaceCount R.tp t = 2

/-- The full discrepancy after expanding the simplex factors. -/
def gamma (a : E → A) (b : F → A) (c : T → A) : A :=
  (∏ e, a e ^ 2)⁻¹ * (∏ f, subfaceProd R.ef a f) *
    (∏ t, subfaceProd R.et a t * (subfaceProd R.ft b t)⁻¹ * c t ^ 2)⁻¹ *
    ∏ p, subfaceProd R.ep a p * (subfaceProd R.fp b p)⁻¹ * subfaceProd R.tp c p

private theorem balance {x y z w : A} (d u : A) (h : y * w = x * z) :
    x⁻¹ * y * (z * d⁻¹ * u)⁻¹ * (w * d⁻¹ * u) = 1 := by
  calc
    _ = (y * w) * (x * z)⁻¹ * ((d⁻¹ * u) * (d⁻¹ * u)⁻¹) := by
      simp only [mul_inv_rev, mul_assoc, mul_left_comm, mul_comm]
    _ = 1 := by rw [h]; simp

/-- Each edge, triangle and tetrahedron factor cancels independently. -/
theorem gamma_eq_one (h : R.LinkCounts) (a : E → A) (b : F → A) (c : T → A) :
    R.gamma a b c = 1 := by
  simp only [gamma, Finset.prod_mul_distrib, Finset.prod_inv_distrib,
    prod_subfaceProd, h.triangle, h.tetra]
  apply balance
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun e _ => by rw [← pow_add, ← pow_add, h.edge]

end FaceRelations

variable {V : Type*} (K : PreAbstractSimplicialComplex V)

/-- Faces of dimension `n` given by their `n + 1` vertices. -/
abbrev Face (n : ℕ) := {s : Finset V // s ∈ K ∧ s.card = n + 1}

/-- All six incidence relations in a simplicial complex are vertex inclusion. -/
def faceRelations : FaceRelations (Face K 1) (Face K 2) (Face K 3) (Face K 4) where
  ef e f := e.val ⊆ f.val
  et e t := e.val ⊆ t.val
  ep e p := e.val ⊆ p.val
  ft f t := f.val ⊆ t.val
  fp f p := f.val ⊆ p.val
  tp t p := t.val ⊆ p.val

variable [Fintype V]

/-- The product over subfaces of a simplex can be evaluated within that
simplex alone, using downward closure of the complex. -/
theorem subfaceProd_eq_powersetCard (d : ℕ) {n : ℕ} (w : Finset V → A) (s : Face K n) :
    subfaceProd (fun t : Face K d => fun u : Face K n => t.val ⊆ u.val)
      (fun t => w t.val) s = ∏ t ∈ s.val.powersetCard (d + 1), w t := by
  let r (t : Face K d) (u : Face K n) := t.val ⊆ u.val
  have mem := fun t => mem_incident r t s
  unfold subfaceProd
  refine Finset.prod_bij (fun t _ => t.val) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro t ht
    exact Finset.mem_powersetCard.mpr ⟨(mem t).mp ht,t.property.2⟩
  · exact fun _ _ _ _ h => Subtype.ext h
  · intro t ht
    obtain ⟨i,e⟩ := Finset.mem_powersetCard.mp ht
    have ne : t.Nonempty := Finset.card_pos.mp (by rw [e]; exact Nat.succ_pos d)
    have m : t ∈ K := (K.isRelLowerSet_faces s.property.1).2 i ne
    exact ⟨⟨t,m,e⟩, (mem _).mpr i, rfl⟩

/-- Faces of dimension `d` in the link of `s`. Their vertices lie
outside `s`, and adjoining `s` must give another face of `K`. -/
def linkFaces (s : Finset V) (d : ℕ) : Finset (Finset V) :=
  ((Finset.univ \ s).powersetCard (d + 1)).filter fun t => s ∪ t ∈ K

/-- The `d`th face number of the link. -/
def linkCount {n : ℕ} (s : Face K n) (d : ℕ) : ℕ := (linkFaces K s.val d).card

private theorem mem_cofaces [Fintype J] (r : I → J → Prop) (i : I) (j : J) :
    j ∈ Finset.univ.filter (r i) ↔ r i j := by simp

/-- Delete the vertices of a fixed face to identify its cofaces with
faces of its link. The inverse is union with the fixed face. -/
theorem cofaceCount_eq_linkCount {n : ℕ} (s : Face K n) (d : ℕ) :
    cofaceCount (fun u : Face K n => fun t : Face K (n + d + 1) => u.val ⊆ t.val) s =
      linkCount K s d := by
  let r (u : Face K n) (t : Face K (n + d + 1)) := u.val ⊆ t.val
  have mem := fun t => mem_cofaces r s t
  unfold cofaceCount linkCount linkFaces
  refine Finset.card_bij (fun t _ => t.val \ s.val) ?_ ?_ ?_
  · intro t ht
    have i : s.val ⊆ t.val := (mem t).mp ht
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_,?_⟩,?_⟩
    · exact Finset.sdiff_subset_sdiff (Finset.subset_univ _) (Finset.Subset.refl _)
    · rw [Finset.card_sdiff_of_subset i, t.property.2, s.property.2]
      omega
    · rw [Finset.union_sdiff_of_subset i]
      exact t.property.1
  · intro a ha b hb e
    apply Subtype.ext
    exact (Finset.union_sdiff_of_subset ((mem a).mp ha)).symm.trans
      ((congrArg (s.val ∪ ·) e).trans (Finset.union_sdiff_of_subset ((mem b).mp hb)))
  · intro t ht
    obtain ⟨ht,m⟩ := Finset.mem_filter.mp ht
    obtain ⟨i,card⟩ := Finset.mem_powersetCard.mp ht
    have dis := (Finset.subset_sdiff.mp i).2.symm
    have eq : (s.val ∪ t).card = n + d + 1 + 1 := by
      rw [Finset.card_union_of_disjoint dis, s.property.2, card]
      omega
    exact ⟨⟨s.val ∪ t,m,eq⟩,(mem _).mpr Finset.subset_union_left,
      Finset.union_sdiff_cancel_left dis⟩

/-- The Euler characteristics of the two-sphere, circle and two points
expressed in terms of face numbers of links in a four-dimensional complex. -/
structure LinkEuler : Prop where
  edge (e : Face K 1) : linkCount K e 0 + linkCount K e 2 = 2 + linkCount K e 1
  triangle (f : Face K 2) : linkCount K f 0 = linkCount K f 1
  tetra (t : Face K 3) : linkCount K t 0 = 2

theorem LinkEuler.counts (h : LinkEuler K) : (faceRelations K).LinkCounts where
  edge e := by
    have w := h.edge e
    rw [← cofaceCount_eq_linkCount, ← cofaceCount_eq_linkCount, ← cofaceCount_eq_linkCount] at w
    exact w
  triangle f := by
    have w := h.triangle f
    rw [← cofaceCount_eq_linkCount, ← cofaceCount_eq_linkCount] at w
    exact w
  tetra t := (cofaceCount_eq_linkCount K t 0).trans (h.tetra t)

/-- The link conditions imply cancellation on an abstract complex. -/
theorem gamma_eq_one_of_links (h : LinkEuler K)
    (a : Face K 1 → A) (b : Face K 2 → A) (c : Face K 3 → A) :
    (faceRelations K).gamma a b c = 1 :=
  (faceRelations K).gamma_eq_one (h.counts K) a b c

end CatLib.TwoCategory.StateSum.Incidence
