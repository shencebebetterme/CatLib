/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 16:56:43 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Braid.Transport
public import CatLib.CategoryTheory.Monoidal.Braid.Generation

/-! # Realization of prescribed coloured braids

An arrow of the braid category is represented by a structural path
between given words exactly when the cartesian action carries the source
tuple to the target tuple. The construction works by Artin induction.
-/

@[expose] public section
noncomputable section
namespace CatLib.Braid
open CategoryTheory MonoidalCategory Functor.LaxMonoidal StringDiagram StringDiagram.Boundary
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {I : Type*} {W X Y Z : Braid}
  {w : (evaluate I).obj W} {x : (evaluate I).obj X}
  {y : (evaluate I).obj Y} {z : (evaluate I).obj Z}

/-- The endpoints are taken as indices so that an arbitrary path may
be used to witness realizability. -/
inductive Realizes : {X Y : Braid} → (X ⟶ Y) →
    (evaluate I).obj X → (evaluate I).obj Y → Prop
  | path {a b : Boundary I} (p : StructuralPath I a b) :
      Realizes p.underlying a.labels b.labels

namespace Realizes
variable {f : W ⟶ X} {g : Y ⟶ Z}

theorem tensor (r : Realizes f w x) (s : Realizes g y z) :
    Realizes (f ⊗ₘ g) (μ (evaluate I) W Y (w, y)) (μ (evaluate I) X Z (x, z)) := by
  cases r with | path p =>
  cases s with | path q =>
  exact .path (p.pair q)

theorem reverse (r : Realizes f w x) : Realizes (inv f) x w := by
  cases r with
  | path p =>
    rw [show inv p.underlying = p.symm.underlying from
      IsIso.inv_eq_of_inv_hom_id (p.iso _).inv_hom_id]
    exact .path _

theorem through (r : Realizes f w x) (s : Realizes g y z)
    (e : X = Y) (h : (evaluate I).map (eqToHom e) x = y) :
    Realizes (f ≫ eqToHom e ≫ g) w z := by
  cases r with | path p =>
  cases s with | path q =>
  let m := Move.ofWord (word_of_labels e h)
  rw [← m.straight e]
  exact .path (p.trans (m.symmetric.trans q))

theorem comp {g : X ⟶ Z} (r : Realizes f w x) (s : Realizes g x z) :
    Realizes (f ≫ g) w z := by
  simpa using r.through s rfl (by simp)

theorem split (X Y : Braid) (v : (evaluate I).obj (X ⊗ Y)) :
    ∃ x y, μ (evaluate I) X Y (x, y) = v := by
  let p := Functor.OplaxMonoidal.δ (evaluate I) X Y v
  refine ⟨p.1, p.2, ?_⟩
  exact types_congr_hom (Functor.Monoidal.δ_μ (evaluate I) X Y) v

theorem id (X : Braid) (x : (evaluate I).obj X) : Realizes (𝟙 X) x x := by
  obtain ⟨n⟩ := X
  induction n with
  | zero => exact .path (.refl .empty)
  | succ n ih =>
    obtain ⟨u, v, rfl⟩ := split ⟨n⟩ strand x
    have s : Realizes (𝟙 strand) v v := .path (.refl (.wire v.2))
    have t := (ih u).tensor s
    rw [id_tensorHom_id] at t
    exact t

/-- Every braid admits a labelled path starting at an arbitrary tuple. -/
theorem of_braid (f : X ⟶ Y) (x : (evaluate I).obj X) :
    Realizes f x ((evaluate I).map f x) := by
  induction f using hom_induction with
  | id X =>
    rw [(evaluate I).map_id, types_id_apply]
    exact id _ _
  | cross =>
    obtain ⟨u, v, rfl⟩ := split strand strand x
    rw [map_swap]
    exact .path (.swap (.wire u.2) (.wire v.2))
  | @tensor A B D E f g ih jh =>
    obtain ⟨u, v, rfl⟩ := split A D x
    rw [map_tuple]
    exact (ih u).tensor (jh v)
  | comp ih jh =>
    rw [(evaluate I).map_comp, types_comp_apply]
    exact (ih x).comp (jh _)
  | @reverse A B f ih =>
    have e := (ih ((evaluate I).map (inv f) x)).reverse
    rw [← types_comp_apply, ← (evaluate I).map_comp, IsIso.inv_hom_id,
      (evaluate I).map_id, types_id_apply] at e
    exact e

theorem endpoints (r : Realizes f w x) (a b : Boundary I)
    (e : a.strands = W) (d : X = b.strands)
    (l : (evaluate I).map (eqToHom e) a.labels = w)
    (k : (evaluate I).map (eqToHom d) x = b.labels) :
    ∃ p : StructuralPath I a b, p.underlying = eqToHom e ≫ f ≫ eqToHom d := by
  cases r with
  | path p =>
    let u := Move.ofWord (word_of_labels e l)
    let v := Move.ofWord (word_of_labels d k)
    refine ⟨u.symmetric.trans (p.trans v.symmetric), ?_⟩
    rw [← u.straight e, ← v.straight d]
    rfl

end Realizes

/-- Existence for every prescribed braid with the required labels. -/
theorem realization_iff (a b : Boundary I) (f : a.strands ⟶ b.strands) :
    (∃ p : StructuralPath I a b, p.underlying = f) ↔ (evaluate I).map f a.labels = b.labels := by
  constructor
  · rintro ⟨p, rfl⟩
    exact p.carries_labels
  · intro h
    have r := Realizes.of_braid f a.labels
    rw [h] at r
    simpa using r.endpoints a b rfl rfl (by simp) (by simp)

end CatLib.Braid
