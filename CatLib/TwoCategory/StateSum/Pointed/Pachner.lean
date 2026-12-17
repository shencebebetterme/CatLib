/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:58:53 +08:00
-/
module

public import CatLib.TwoCategory.StateSum.Pointed.Surgery

/-! # Bistellar invariance of the pointed four-dimensional sum

Douglas–Reutter §§3.2, 3.4.2 and 4. For the ordinary group case
flatness and the five-object coherence of the pentagon modification
suffice. The move is relative to every common exterior edge. No
assumption that the input chain is a manifold is needed.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwoCategory.StateSum
open Pointed.Pentagon
open scoped Classical

variable {V G A : Type*} [Group G] [CommGroup A]
    {u : Fin 6 → V} {g : FieldData V G} (M : Model G A)

theorem cluster_weight (u : Fin 6 → V) (g : FieldData V G) (p : Bool) (S : Finset (Fin 6)) :
    amplitude M (cluster u p S) g = ∏ i ∈ S, weight M g (facet u p i) := by
  rw [amplitude, cluster, List.map_map, Finset.prod_map_toList]
  rfl

theorem cluster_opposite (u : Fin 6 → V) (g : FieldData V G) (p : Bool) (S : Finset (Fin 6)) :
    amplitude M (cluster u (!p) S) g = (amplitude M (cluster u p S) g)⁻¹ := by
  rw [cluster_weight, cluster_weight, ← Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have e : sign (!p) i = !(sign p i) := by unfold sign; split <;> rfl
  simp only [weight,facet,e,orient_not]

/-- The signed 10j product around an entire 5-simplex is one.
The six factors are the components of the two pentagon pastings. -/
theorem boundary_weight (h : Flat (cluster u true Finset.univ) g) :
    amplitude M (cluster u true Finset.univ) g = 1 := by
  let f (i j : Fin 6) := g (u i) (u j)
  have t (i j l : Fin 6) : f i l = f i j * f j l :=
    (h.triple ⟨i,rfl⟩ ⟨j,rfl⟩ ⟨l,rfl⟩).symm
  rw [cluster_weight]
  simp only [Fin.prod_univ_succ,Fin.prod_univ_zero,mul_one]
  let w := M.scalar
  change w (f 1 2) (f 2 3) (f 3 4) (f 4 5) *
    ((w (f 0 2) (f 2 3) (f 3 4) (f 4 5))⁻¹ *
    (w (f 0 1) (f 1 3) (f 3 4) (f 4 5) *
    ((w (f 0 1) (f 1 2) (f 2 4) (f 4 5))⁻¹ *
    (w (f 0 1) (f 1 2) (f 2 3) (f 3 5) *
    (w (f 0 1) (f 1 2) (f 2 3) (f 3 4))⁻¹)))) = 1
  rw [t 0 1 2,t 1 2 3,t 2 3 4,t 3 4 5]
  have e := M.cocycle (f 0 1) (f 1 2) (f 2 3) (f 3 4) (f 4 5)
  exact (show _ = _ from by
    refine Eq.trans ?_ (div_eq_one.mpr e)
    simp only [w,div_eq_mul_inv,mul_inv]
    ac_rfl)

/-- All ordered 1–5, 2–4 and 3–3 identities and their inverses.
The subset is unrestricted. No permutation of the given order is made. -/
theorem local_move (h : Flat (cluster u true Finset.univ) g)
    (p : Bool) (S : Finset (Fin 6)) :
    amplitude M (cluster u p S) g = amplitude M (cluster u (!p) Sᶜ) g := by
  rw [cluster_opposite, ← mul_eq_one_iff_eq_inv, cluster_weight, cluster_weight,
    Finset.prod_mul_prod_compl, ← cluster_weight]
  cases p with
  | true => exact boundary_weight M h
  | false =>
    rw [show false = !true from rfl, cluster_opposite, boundary_weight M h, inv_one]

variable {O : Chain V}

namespace Patch
variable (P Q : Patch O u)

/-- Join the two explicitly inverse coloring changes through the
fully labelled 5-simplex boundary. -/
def transport : Color P.region G ≃ Color Q.region G :=
  P.expand.trans Q.expand.symm

theorem unchanged (t : Color P.region G) (x y : V) (e : Edge O x y) :
    (P.transport Q t).val x y = t.val x y :=
  (Q.cut_edge _ ((edge_append _ _ _ _).mpr (.inl e))).trans
    (P.fixed t.property _ _ ((edge_append _ _ _ _).mpr (.inl e)))

theorem transported (side : Q.side = P.sideᶜ) (sign : Q.pos = !P.pos)
    (t : Color P.region G) :
    amplitude M P.region t.val = amplitude M Q.region (P.transport Q t).val := by
  let a := (P.expand t : Color (fullBoundary O u) G)
  have h : Flat (cluster u true Finset.univ) a.val := ((flat_append _ _ _).mp a.property.flat).2
  calc
    _ = amplitude M P.region a.val :=
      (amplitude_congr M (P.fixed t.property)).symm
    _ = amplitude M Q.region a.val := by
      unfold region ball
      rw [amplitude_append, amplitude_append, side, sign, local_move M h P.pos P.side]
    _ = _ := (amplitude_congr M (fun _ _ e => Q.cut_edge a.val e)).symm

end Patch

variable {k : Type*} [Field k] [Fintype V] [Fintype G] (N : Model G kˣ)

theorem pachner (P Q : Patch O u) (side : Q.side = P.sideᶜ) (sign : Q.pos = !P.pos) :
    Z N P.region = Z N Q.region :=
  Z_eq_of_equiv N (P.transport Q) (Patch.transported N P Q side sign)

theorem Z_perm {C D : Chain V} (h : C.Perm D) : Z N C = Z N D := by
  have e (g : FieldData V G) : Legal C g ↔ Legal D g := by
    have e1 : Flat C g ↔ Flat D g := by simp only [Flat,h.mem_iff]
    have e2 (x y) : Edge C x y ↔ Edge D x y := by simp only [Edge,h.mem_iff]
    exact ⟨fun a => ⟨e1.mp a.flat, fun x y l m => a.outside x y l (mt (e2 x y).mp m)⟩,
      fun a => ⟨e1.mpr a.flat, fun x y l m => a.outside x y l (mt (e2 x y).mpr m)⟩⟩
  exact Z_eq_of_equiv N (Equiv.subtypeEquivRight e) (fun g => (h.map (weight N g.val)).prod_eq)

/-- Ordered bistellar equivalence in a common pool of vertex names.
Each step can have any exterior and either orientation. -/
inductive Bistellar : Chain V → Chain V → Prop
  | perm {C D} (h : List.Perm C D) : Bistellar C D
  | move {U : Fin 6 → V} {E : Chain V} (inj : Function.Injective U)
      (P Q : Patch E U) (s : Q.side = P.sideᶜ) (p : Q.pos = !P.pos) :
      Bistellar P.region Q.region
  | symm {C D} : Bistellar C D → Bistellar D C
  | trans {C D E} : Bistellar C D → Bistellar D E → Bistellar C E

theorem invariant {C D : Chain V} (h : Bistellar C D) : Z N C = Z N D := by
  induction h with
  | perm e => exact Z_perm N e
  | move _ P Q s p => exact pachner N P Q s p
  | symm _ ih => exact ih.symm
  | trans _ _ i j => exact i.trans j

end CatLib.TwoCategory.StateSum
