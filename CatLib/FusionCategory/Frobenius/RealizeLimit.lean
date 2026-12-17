/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 05:12:09 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LimitFrames
public import CatLib.FusionCategory.Frobenius.RealizeSlots

/-! # Realizing the structural limit in the original field

Fix the finitely many reference structural constants when choosing
the field isomorphism. A single normalized system of bases then
realizes the limit in the original category. This avoids any choice
of equivalences between categories over different fields.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoordinates
open CategoryTheory MonoidalCategory Filter FusionMultiplicity FusionMultiplicity.Rules
open Reynolds UltraLimit FusionTree
open scoped Classical NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {I M J : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} {k : Type} [Field k] (P : N.RigidForm k)
    (B : J → BraidedCategory P.Space)

abbrev CoeffIndex (I M : Type) := I × I × I × I × Path I M × Path I M

def constants : Set k :=
  Set.range (fun t : CoeffIndex I M =>
    P.data.F t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2) ∪
  Set.range (fun t : CoeffIndex I M =>
    P.data.G t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2) ∪
  Set.range (fun t : J × Index I M => braid P.data (B t.1) t.2)

theorem constants_finite [Finite J] : (constants P B).Finite :=
  ((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)

variable {U : Ultrafilter ℕ} {w : AbsoluteValue k ℝ≥0}
    (e : k ≃+* FieldLimit U w)
    (he : ∀ x ∈ constants P B, e x = incl U w x)

include he in
theorem recoupling_fixed : P.data.map e.toRingHom = P.data.map (incl U w) := by
  apply Recoupling.ext_blocks
  · funext a b c d s t i j
    exact he _ (.inl (.inl ⟨(a,b,c,d,(s,i),(t,j)),rfl⟩))
  · funext a b c d s t j i
    exact he _ (.inl (.inr ⟨(a,b,c,d,(s,i),(t,j)),rfl⟩))

include he in
theorem crossings_fixed (j : J) :
    e.toRingHom ∘ braid P.data (B j) = incl U w ∘ braid P.data (B j) := by
  funext t
  exact he _ (.inr ⟨(j,t),rfl⟩)

structure Realized (b : ℕ → Bases N k) (b' : Bases N k) : Prop where
  cup : ∀ a, Specializes U w (fun n => Vacuum.entry P a (gauge (b n)))
    (e (Vacuum.entry P a (gauge b')))
  cap : ∀ a, Specializes U w (fun n => Vacuum.entry P a (gauge (b n))⁻¹)
    (e (Vacuum.entry P a (gauge b')⁻¹))
  crossing : ∀ j t, Specializes U w (fun n => (data N).act (gauge (b n)) (braid P.data (B j)) t)
    (e ((data N).act (gauge b') (braid P.data (B j)) t))
  forward : ∀ a c d l x y, Specializes U w (fun n => (gauge (b n) • P.data).F a c d l x y)
    (e ((gauge b' • P.data).F a c d l x y))
  backward : ∀ a c d l x y, Specializes U w (fun n => (gauge (b n) • P.data).G a c d l x y)
    (e ((gauge b' • P.data).G a c d l x y))

theorem entry_map (a : I) (v : N.VertexGauge k) :
    e (Vacuum.entry P a v) = Vacuum.entry P a (mapGauge e.toRingHom v) := by
  unfold Vacuum.entry
  rw [← map_vertex]
  rfl

include he in
theorem realize_limit {b : ℕ → Bases N k} {u : N.VertexGauge (FieldLimit U w)}
    (h : FrameLimit P B w U (fun n => gauge (b n)) u) :
    ∃ b' : Bases N k, Normalized b' ∧ Realized P B e b b' := by
  let b' := realize (mapGauge e.symm.toRingHom u)
  have hg : mapGauge e.toRingHom (gauge b') = u := by
    unfold b'
    rw [gauge_realize]
    funext t
    exact Units.ext (Matrix.ext fun i j => e.apply_symm_apply _)
  have hr : (gauge b' • P.data).map e.toRingHom = u • P.data.map (incl U w) := by
    rw [Recoupling.map_smul,hg,recoupling_fixed P B e he]
  refine ⟨b',normalized_realize _,?_,?_,?_,?_,?_⟩
  · intro a
    rw [entry_map,hg]
    exact (h.vacuum a).1
  · intro a
    rw [entry_map,map_inv,hg]
    exact (h.vacuum a).2
  · intro j t
    have hx := (data N).map e.toRingHom (gauge b') (braid P.data (B j))
    rw [hg,crossings_fixed P B e he j] at hx
    have hj := h.braid j t
    rw [← hx] at hj
    exact hj
  · intro a c d l x y
    have hx := h.forward a c d l x y
    rw [← hr] at hx
    exact hx
  · intro a c d l x y
    have hx := h.backward a c d l x y
    rw [← hr] at hx
    exact hx

end CatLib.Frobenius.BraidCoordinates
