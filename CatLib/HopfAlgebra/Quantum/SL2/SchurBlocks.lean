/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:54:25 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.SL2.TraceCategory
public import CatLib.CategoryTheory.Semisimple.SchurGenerators

/-! # Schur generators of a quantum trace quotient

A resolution of each identity through a Schur family plus trace-zero
terms descends to an actual splitting through the images of the family.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumSL2.Generators.Summand
open CategoryTheory Matrix QuantumSL2Generator
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {k : Type} [Field k] {G : Generators k} {L : Family k}
    (D : ∀ a, Envelope G (L.act a)) (hs : L.IsSchur)

local notation "P" => project G

/-- One chosen presentation of each Schur module in the source. -/
def block (i : L.Label) : Summand G := ⟨L.J i,L.act i,D i⟩

def simpleObject (i : L.Label) : Quotient G := (P).obj (block D i)

include hs in
theorem id_survives (i : L.Label) : 𝟙 (simpleObject D i) ≠ 0 := by
  intro h
  have e : (P).map (𝟙 (block D i)) = 0 := ((P).map_id _).trans h
  have t := ((qtrace G).map_zero_iff _).mp e (𝟙 _)
  rw [Category.id_comp] at t
  change trace ((L.act i).ops K * 1) = 0 at t
  rw [Matrix.mul_one] at t
  exact hs.dimension i t

include hs in
theorem scalar_bijective (i : L.Label) :
    Function.Bijective (algebraMap k (CategoryTheory.End (simpleObject D i))) := by
  have : Nontrivial (CategoryTheory.End (simpleObject D i)) :=
    nontrivial_of_ne 1 0 (fun e => id_survives D hs i (congrArg CategoryTheory.End.asHom e))
  refine ⟨(algebraMap k _).injective, fun f => ?_⟩
  obtain ⟨g,hg⟩ := (P).map_surjective (X := block D i) (Y := block D i) f.asHom
  obtain ⟨c,hc⟩ := hs.schur i _ g.property
  have w : g = c • 𝟙 _ := Subtype.ext hc
  rw [w, Functor.map_smul, CategoryTheory.Functor.map_id] at hg
  exact ⟨c, CategoryTheory.End.ext hg⟩

include hs in
theorem orthogonal {i j : L.Label} (ne : i ≠ j) (f : simpleObject D i ⟶ simpleObject D j) :
    f = 0 := by
  obtain ⟨g,rfl⟩ := (P).map_surjective (X := block D i) (Y := block D j) f
  have z : g = 0 := Subtype.ext (hs.disjoint _ _ ne.symm _ g.property)
  rw [z,Functor.map_zero]

/-- A strongly negligible endomorphism dies in the trace quotient. -/
theorem project_zero {X : Summand G} (f : X ⟶ X) (h : TraceZero X.act.ops f.val) :
    (P).map f = 0 := by
  apply ((qtrace G).map_zero_iff _).mpr
  intro g
  have l : DividedIntertwines X.act X.act g.val := g.property
  change trace (X.act.ops K * (g.val * f.val)) = 0
  rw [Resolution.cycle (show DividedIntertwines X.act X.act f.val from f.property)]
  simpa only [Matrix.mul_assoc] using h g.val (l.basic E).symm

private abbrev Factor (X : Quotient G) :=
  Σ i : L.Label, (X ⟶ simpleObject D i) × (simpleObject D i ⟶ X)

private def composite {X : Quotient G} (t : Factor D X) := t.2.1 ≫ t.2.2

private theorem generate_aux (X : Summand G) {m : Matrix X.I X.I k}
    (r : Resolution L X.act m) :
    ∃ (f : X ⟶ X) (n : ℕ) (s : Fin n → Factor D ((P).obj X)),
      TraceZero X.act.ops (m - f.val) ∧ ∑ i, composite D (s i) = (P).map f := by
  induction r with
  | @discard m h =>
    refine ⟨0, 0, Fin.elim0, ?_, by simp⟩
    change TraceZero _ (m - 0)
    rwa [sub_zero]
  | @factor a i p hi hp =>
    let v : X ⟶ block D a := ⟨p,hp⟩
    let u : block D a ⟶ X := ⟨i,hi⟩
    refine ⟨v ≫ u, 1, fun _ => ⟨a, (P).map v, (P).map u⟩, ?_, ?_⟩
    · change TraceZero _ (i * p - i * p)
      rw [sub_self]
      intro _ _
      simp
    simp only [Fin.sum_univ_one, composite, CategoryTheory.Functor.map_comp]
  | @add x y hx hy ix iy =>
    obtain ⟨f,n,s,h,e⟩ := ix
    obtain ⟨g,m,t,j,d⟩ := iy
    refine ⟨f + g, n + m, Fin.append s t, ?_, ?_⟩
    · change TraceZero _ (x + y - (f.val + g.val))
      rw [show x + y - (f.val + g.val) = x - f.val + (y - g.val) by abel]
      exact h.add j
    rw [Fin.sum_univ_add, Functor.map_add]
    simp only [Fin.append_left, Fin.append_right, e, d]

theorem generate (X : Summand G) (r : Resolution L X.act 1) :
    ∃ (n : ℕ) (a : Fin n → L.Label) (p : ∀ i, (P).obj X ⟶ simpleObject D (a i))
      (u : ∀ i, simpleObject D (a i) ⟶ (P).obj X), ∑ i, p i ≫ u i = 𝟙 _ := by
  obtain ⟨f,n,s,h,e⟩ := generate_aux D X r
  refine ⟨n, fun i => (s i).1, fun i => (s i).2.1, fun i => (s i).2.2, e.trans ?_⟩
  have z := project_zero (𝟙 X - f) h
  rw [Functor.map_sub, CategoryTheory.Functor.map_id, sub_eq_zero] at z
  exact z.symm

/-- Orthogonal matrix blocks giving every object of the quotient. -/
def schurGenerators (r : ∀ X : Summand G, Resolution L X.act 1) :
    SchurGenerators k L.Label (Quotient G) where
  obj := simpleObject D
  scalars := scalar_bijective D hs
  orthogonal := orthogonal D hs
  generate X := generate D X.as (r X.as)

end CatLib.QuantumSL2.Generators.Summand
