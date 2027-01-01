/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 09:09:43 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedInertia.InertiaPower

/-! # Two tests for the subgroup of inertia at an integral collision
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open ColoredBraid Sphere ColoredCoordinates
open CatLib.Frobenius.External.Companion.Affine Affine.NormalExtension
attribute [local instance 1800] UniqueFactorizationMonoid.instIsIntegrallyClosed

variable {ι : Type*} {n : ℕ} {w : Fin n → ι} {l K : Type} [Field l] [Finite l] [Field K]
    [Algebra (AlgebraicClosure l) K] (M : Detectors.Frame (colorConstants w l) K)
    (Y : RootFrame (colorExtension w l))

local notation "𝕜" => AlgebraicClosure l

variable [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP l p]
    (T : PrimeAction (colorConstants w l) p)
    {φ : (colorChart w l).tameGroup p ≃ₜ* (colorChart w l).tameGroup p}
variable {M Y}
variable {hn : (n:AlgebraicClosure l) ≠ 0} {q : stabilizer w →* (colorChart w l).tameGroup p}
    {i : Choice (Form n)} {Z : Set (Form n)} {c : Form n → AlgebraicClosure l} {d : Form n}
    {s : Equiv.Perm (Fin n)} {S : Set (Fin n)} {e : Edge n} {b : stabilizer w}

/-- The subgroup actually comes from inertia on a curve. Its image at
each Kummer layer contains a primitive element at the marked direction. -/
def TurnModel (M : Detectors.Frame (colorConstants w l) K) (Y : RootFrame (colorExtension w l))
    (hn : (n:𝕜) ≠ 0) (p : ℕ) : Prop :=
  ∀ (s : Equiv.Perm (Fin n)) (S : Set (Fin n)) (e : Edge n), diff e ∈ vanishing S →
    ∀ i, Priority (vanishing S) i → ∃ H : Subgroup ((colorChart w l).tameGroup p),
      IsCompact (H : Set ((colorChart w l).tameGroup p)) ∧
      (H : Set ((colorChart w l).tameGroup p)) ⊆ (colorChart w l).tameMap p '' (colorChart w l).loops ⊤ ∧
      (∀ u ∈ H, ∃ g : Gal(K/(M.field Y hn)),
        Above (⊤ : IntermediateField 𝕜 K) i (vanishing S) (terms S (numbered 𝕜 s) 1) g ∧
        tameDeck M Y p (ordered (M.independent Y) hn g (colorPerm w)) = u) ∧
      PrimitiveAt (M.independent Y) hn (tameDeck M Y p) i (vanishing S)
        (terms S (numbered 𝕜 s) 1) (diff e) H

omit [IsAlgClosed K] [Fact p.Prime] [CharP l p] in
theorem TurnModel.trivial (a : TurnModel M Y hn p) (size : 2 ≤ n) :
    1 ∈ (colorChart w l).tameMap p '' (colorChart w l).loops ⊤ := by
  let e : Edge n := ⟨(⟨0,by omega⟩,⟨1,by omega⟩),by simp⟩
  obtain ⟨i,o⟩ := priority (vanishing (univ : Set (Fin n)))
  obtain ⟨H,_,m,_⟩ := a 1 univ e ((vanishing_iff _).mpr ⟨mem_univ _,mem_univ _⟩) i o
  exact m H.one_mem

theorem TurnModel.twist (a : TurnModel M Y hn p)
    (r : MarkedLevels (M.independent Y) hn (tameDeck M Y p) q)
    (size : 2 ≤ n) (count : n ≤ Nat.card l) (large : n < p)
    (v : OpenChart.Pulls T (colorChart w l) φ) (m : b ∈ twists (stabilizer w)) :
    q b ∈ (colorChart w l).tameMap p '' (colorChart w l).loops ⊤ ∧
      IsConj (q b ^ p) (φ (q b)) := by
  by_cases ne : b = 1
  · rw [ne,map_one,map_one,one_pow]
    exact ⟨a.trivial size,IsConj.refl _⟩
  obtain ⟨s,S,e,t⟩ := choose_turn b m ne
  obtain ⟨i,o⟩ := priority (vanishing S)
  obtain ⟨H,cl,sub,u,prim⟩ := a s S e t.1 i o
  have := M.algebraic Y hn
  obtain ⟨x,h,c⟩ := r.prescribed large t o prim cl
  refine ⟨loop_conj (sub h) c,?_⟩
  obtain ⟨g,d,rfl⟩ := u _ h
  have z := Shape.cluster (numbered_cluster (k := 𝕜) large s S) t.1
  have f := r.cyclotomic T count v z (numbered_invariant _ _ _) d
  exact ((IsConj.pow p c.symm).trans f).trans (φ.toMonoidHom.map_isConj c)

theorem TurnModel.marked (a : TurnModel M Y hn p)
    (r : MarkedLevels (M.independent Y) hn (tameDeck M Y p) q)
    (size : 2 ≤ n) (count : n ≤ Nat.card l) (large : n < p)
    (v : OpenChart.Pulls T (colorChart w l) φ) :
    MarkedAction φ (q '' twists (stabilizer w)) ∧
      q '' twists (stabilizer w) ⊆ (colorChart w l).tameMap p '' (colorChart w l).loops ⊤ := by
  constructor
  · rintro _ ⟨b,m,rfl⟩
    obtain ⟨z,e⟩ := isConj_iff.mp (a.twist T r size count large v m).2
    exact ⟨z,p,(Fact.out : p.Prime).pos,e.symm⟩
  rintro _ ⟨b,m,rfl⟩
  exact (a.twist T r size count large v m).1

end CatLib.Frobenius.External.Companion.Specialization.Arrangement.Diagonal
