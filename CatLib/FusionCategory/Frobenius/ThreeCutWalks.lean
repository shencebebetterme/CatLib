/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:08:15 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.WalkDescent
public import CatLib.FusionCategory.Frobenius.TripleBoundary

/-! # Generating the moving group from three boundary components

Take three components, each cutting off a different mark. The first
meets the other two. The connecting paths go through those intersections.
Only the monodromy of the connectors matters.
-/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.PathGeometry
open CategoryTheory
open scoped Classical unitInterval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {X : Type} [TopologicalSpace X]

open Path.Homotopic
variable {G : Type} [Group G]
local notation "Q" => Path.Homotopic.Quotient

open groupCohomology Boundary
variable (T : Transport X G)

open External Disk.Cuts

variable {Z : Fin 3 → Type} [∀ j, TopologicalSpace (Z j)]
  (f : ∀ j, C(Z j,X)) (z : ∀ j, Z j)

/-- The two paths reach the same intersection point in the same
transport coordinates. They can have nontrivial transport individually. -/
def Meets (j : Fin 3) : Prop :=
  ∃ (u : Z 0) (v : Z j) (a : Path (z 0) u) (b : Path (z j) v),
    f 0 u = f j v ∧ (T.pull (f 0)).along a = (T.pull (f j)).along b

theorem meets_of_common (j : Fin 3) (e : f 0 (z 0) = f j (z j)) :
    Meets T f z j :=
  ⟨_,_,Path.refl _,Path.refl _,e,by rw [Transport.along_refl,Transport.along_refl]⟩

theorem connector (j : Fin 3) (h : Meets T f z j) :
    ∃ p : Q (f 0 (z 0)) (f j (z j)), Walk f p ∧ T.label p = 1 := by
  obtain ⟨u,v,a,b,e,l⟩ := h
  have join {x y s t : X} {p : Q x s} {q : Q y t} (hp : Walk f p) (hq : Walk f q)
      (eq : s = t) (hl : T.label p = T.label q) :
      ∃ r : Q x y, Walk f r ∧ T.label r = 1 := by
    subst t
    exact ⟨_,.join hp (.reverse hq),by rw [T.trans,T.label_symm,hl,inv_mul_cancel]⟩
  exact join (.edge 0 a) (.edge j b) e l

theorem component_le (j : Fin 3) (h : j ≠ 0 → Meets T f z j) :
    ((T.pull (f j)).loops (z j)).range ≤ walkGroup T f (f 0 (z 0)) := by
  have conn : ∃ p : Q (f 0 (z 0)) (f j (z j)), Walk f p ∧ T.label p = 1 := by
    by_cases e : j = 0
    · subst j; exact ⟨_,.refl _,T.refl _⟩
    exact connector T f z j (h e)
  obtain ⟨p,hp,lp⟩ := conn
  rintro _ ⟨g,rfl⟩
  change ∃ r : Q _ _, Walk f r ∧ T.label r = (T.pull (f j)).label g.toPath
  induction g.toPath with | mk q =>
  refine ⟨_,.join (.join hp (.edge j q)) (.reverse hp),?_⟩
  rw [T.trans,T.trans,T.label_symm,lp,inv_one,one_mul,mul_one]
  rfl

variable {n r : ℕ} {S : Finset ℕ}

/-- Only the three components and two incidences in a star are used. -/
structure ThreeCuts (T : Transport X (orderedMoving (n := n) r 1 S)) (f : ∀ j, C(Z j,X)) (z : ∀ j, Z j) where
  omitMark : Fin 3 ↪ S
  meet : ∀ j, j ≠ 0 → Meets T f z j
  lift : ∀ k, ∀ i j : S, i < j → i ≠ omitMark k → j ≠ omitMark k →
    Chord.edge n r i j ∈ ((T.pull (f k)).loops (z k)).range
  split : ∀ k, ∃ face : OrderedFace n S,
    ((T.pull (f k)).loops (z k)).range ≤ face.cut r

theorem avoid_pair (e : Fin 3 ↪ S) (i j : S) : ∃ k, i ≠ e k ∧ j ≠ e k := by
  by_contra! h
  have sub : Finset.univ.map e ⊆ ({i,j} : Finset S) := by
    intro a ha
    rcases Finset.mem_map.mp ha with ⟨k,hk,e⟩
    subst a
    simp only [Finset.mem_insert,Finset.mem_singleton]
    exact or_iff_not_imp_left.mpr fun ne => (h k (Ne.symm ne)).symm
  have e := (Finset.card_le_card sub).trans Finset.card_le_two
  simp at e

variable {f : ∀ j, C(Z j,X)} {z : ∀ j, Z j} {U : Transport X (orderedMoving (n := n) r 1 S)} (D : ThreeCuts U f z)
include D

theorem ThreeCuts.generated (i j : S) (ij : i < j) :
    Chord.edge n r i j ∈ walkGroup U f (f 0 (z 0)) := by
  obtain ⟨k,hi,hj⟩ := avoid_pair D.omitMark i j
  exact component_le U f z k (D.meet k) (D.lift k i j ij hi hj)

theorem ThreeCuts.detect [∀ j, PathConnectedSpace (Z j)] (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
    (s : Representatives U B f) :
    JointOn (fun face : OrderedFace n S => (face.cut r).subtype) B := by
  intro b h
  have localEq (j) : TrivialAlong b ((U.pull (f j)).loops (z j)) := by
    obtain ⟨face,le⟩ := D.split j
    obtain ⟨v,hv⟩ := h face
    exact ⟨v,fun g => hv ⟨_,le ⟨g,rfl⟩⟩⟩
  obtain ⟨v,hv⟩ := descend U B f (f 0 (z 0)) z s b localEq
  exact Chord.global_of_edges B b v fun i j ij => hv ⟨_,D.generated i j ij⟩

end CatLib.Frobenius.PathGeometry
