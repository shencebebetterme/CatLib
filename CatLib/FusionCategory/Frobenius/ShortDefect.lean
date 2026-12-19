/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:16:08 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.CornerGeometry

/-! # Testing the entire boundary kernel with one short twist

After solving on every interval avoiding i, the remaining equation on
the short twist from i to j detects the class. Its defect is defined
modulo the change of primitive on the first branch. The possible values
lie in an intersection computed entirely from the coefficient system.
-/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.Defect
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {n r : ℕ} {S : Finset ℕ}
    (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
local notation "T" => bothEnds (S := S) n r

def Primitive (i : S) (b : cocycles₁ B) (v : B) : Prop :=
  ∀ a c : S, a ≠ i → c ≠ i → B.ρ (T a c) v - v = b (T a c)

def Local (b : cocycles₁ B) : Prop :=
  ∀ f : OrderedFace n S, TrivialAlong b (f.cut r).subtype

def fixed (i k : S) : Submodule ℂ B where
  carrier := {v | ∀ a c : S, a ≠ i → c ≠ i → a ≠ k → c ≠ k → B.ρ (T a c) v = v}
  zero_mem' := fun _ _ _ _ _ _ => map_zero _
  add_mem' := fun {x y} hx hy a c u v w z => by
    rw [map_add,hx a c u v w z,hy a c u v w z]
  smul_mem' := fun t x hx a c u v w z => by rw [map_smul,hx a c u v w z]

def changeMap (i j : S) : End ℂ B := B.ρ (T i j) - 1

def ambiguity (i j : S) := (fixed B i i).map (changeMap B i j)

def possible (i j : S) : Submodule ℂ B :=
  ⨅ k : S, ⨅ (_ : k ≠ i), ⨅ (_ : k ≠ j), (fixed B i k).map (changeMap B i j)

theorem ambiguity_le (i j : S) : ambiguity B i j ≤ possible B i j := by
  apply le_iInf
  intro k
  exact le_iInf fun _ => le_iInf fun _ => Submodule.map_mono
    (fun _ h a c u v _ _ => h a c u v u v)

variable {B} {i j m : S} {b : cocycles₁ B} {v : B}

theorem Primitive.difference {k : S} {u : B} (hv : Primitive B i b v)
    (hu : Primitive B k b u) : u - v ∈ fixed B i k := by
  intro a c ai ci ak ck
  rw [map_sub,eq_add_of_sub_eq (hu a c ak ck),eq_add_of_sub_eq (hv a c ai ci)]
  abel

variable (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
include ok size

theorem Local.primitive (hb : Local B b) (k : S) : ∃ u, Primitive B k b u :=
  omitted B b ok size hb k

theorem Primitive.mem_possible (hb : Local B b) (hv : Primitive B i b v) (j : S) :
    b (T i j) - changeMap B i j v ∈ possible B i j := by
  refine (Submodule.mem_iInf _).mpr fun k => (Submodule.mem_iInf _).mpr fun ki =>
    (Submodule.mem_iInf _).mpr fun kj => ?_
  obtain ⟨u,hu⟩ := hb.primitive ok size k
  refine ⟨u - v,hv.difference hu,?_⟩
  rw [map_sub]
  exact congrArg (· - changeMap B i j v) (hu i j ki.symm kj.symm)

variable [FiniteDimensional ℂ B] (hr : 0 < r) (irr : B.ρ.IsIrreducible)
  (im : Gap i m) (mj : Gap m j)
include hr irr im mj

theorem Primitive.one_short (hb : Local B b) (hv : Primitive B i b v)
    (e : changeMap B i j v = b (T i j)) : H1π B b = 0 := by
  by_contra bad
  choose x hx using hb.primitive ok size
  let y := Function.update x i v
  have hy (k : S) : Primitive B k b (y k) := by
    by_cases h : k = i
    · subst k; simpa [y] using hv
    simpa [y,h] using hx k
  have w : WindowWitness B b y := ⟨hr,ok,size,irr,hb,bad,hy⟩
  apply (w.short im mj).1
  change delta (homogeneous b) i j (y i, 1) = 0
  rw [show y i = v by simp [y]]
  exact (zero_iff b _ _).mpr e

theorem Primitive.test (hb : Local B b) (hv : Primitive B i b v) :
    b (T i j) - changeMap B i j v ∈ ambiguity B i j ↔ H1π B b = 0 := by
  constructor
  · rintro ⟨u,hu,eq⟩
    have h : Primitive B i b (u+v) := by
      intro a c ai ci
      rw [map_add,hu a c ai ci ai ci,← hv a c ai ci]
      abel
    exact h.one_short ok size hr irr im mj hb (by rw [map_add,eq,sub_add_cancel])
  intro h
  obtain ⟨u,hu⟩ := (H1π_eq_zero_iff b).mp h
  have pu : Primitive B i b u := fun a c _ _ => congrFun hu (T a c)
  exact ⟨u-v,hv.difference pu,by rw [map_sub]; exact congrArg (· - changeMap B i j v) (congrFun hu (T i j))⟩

end CatLib.Frobenius.External.Chord.Defect
