/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:59:51 +08:00
-/
module

public import CatLib.Models.RankFive.Tables
public import CatLib.Classification.RankFive.Integral.Tensor

/-! # Sieve for duality and associativity in the rank-five integral case

Only two tests of duality and two coefficients of associativity are needed
to reduce the list of symmetric tensors. All accepted records are provisional.
-/

@[expose] public section
namespace CatLib.RankFive.Integral

structure Record where
  profile : Profile
  flip : Flip
  cube : Cube
  deriving DecidableEq, Repr

def Record.rule (r : Record) := r.cube.rule r.flip

private def checkDual (u : Flip) (t : FusionTable 5) (i j k : Fin 5) : Bool :=
  t i j (u.atLabel k) == t (u.atLabel j) (u.atLabel i) k

private def dot (a b : Fin 5 → ℕ) := a 0*b 0 + a 1*b 1 + a 2*b 2 + a 3*b 3 + a 4*b 4

private def checkAssoc (t : FusionTable 5) (i j k l : Fin 5) : Bool :=
  dot (t i j) (fun a => t a k l) == dot (t j k) (fun a => t i a l)

private def admissible (u : Flip) (t : FusionTable 5) : Bool :=
  checkDual u t 3 3 4 && checkDual u t 2 2 3 && checkAssoc t 3 2 4 4 && checkAssoc t 3 4 4 3

private theorem necessary {u : Flip} {t : FusionTable 5} (h : t.Laws 0 u.atLabel) :
    admissible u t = true := by
  have d (i j k) : checkDual u t i j k = true := by
    unfold checkDual
    rw [h.dual_mul i j,h.dual_involutive]
    exact beq_self_eq_true _
  have a (i j k l) : checkAssoc t i j k l = true := by
    apply beq_iff_eq.mpr
    simpa [dot,Fin.sum_univ_succ,← add_assoc] using h.assoc i j k l
  simp only [admissible,d,a,Bool.and_self]

private def solveProfile (p : Profile) : List Record :=
  flips.flatMap fun u =>
    if p.a = p.dims u.a ∧ p.b = p.dims u.b ∧ p.c = p.dims u.c ∧ p.d = p.dims u.d then
      ((solve p u).filter fun x => admissible u (x.rule u)).map fun x => ⟨p,u,x⟩
    else []

/-- Provisional assignment of records to catalogue entries, including
the permutation that restores the published numbering. -/
def assigned : List (Record × Model × Flip) :=
  [(⟨⟨1,1,1,1⟩,⟨2,1,4,3⟩,⟨0,0,0,1,0,0,0,1,0,0,0,1,0,0,0,1,0,0,0,0⟩⟩,.vecC5,⟨1,4,2,3⟩),
   (⟨⟨1,1,1,1⟩,⟨2,1,4,3⟩,⟨0,0,1,0,0,0,0,0,0,1,0,0,1,1,0,0,0,0,0,0⟩⟩,.vecC5,⟨1,4,3,2⟩),
   (⟨⟨1,1,1,1⟩,⟨3,4,1,2⟩,⟨0,0,0,1,1,0,0,0,0,0,0,0,0,1,0,0,0,0,1,0⟩⟩,.vecC5,⟨1,2,4,3⟩),
   (⟨⟨1,1,1,1⟩,⟨3,4,1,2⟩,⟨0,1,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,1,0,0⟩⟩,.vecC5,⟨1,3,4,2⟩),
   (⟨⟨1,1,1,1⟩,⟨4,3,2,1⟩,⟨0,0,1,0,1,0,0,0,0,0,0,0,0,0,0,1,0,1,0,0⟩⟩,.vecC5,⟨1,2,3,4⟩),
   (⟨⟨1,1,1,1⟩,⟨4,3,2,1⟩,⟨0,1,0,0,0,0,0,1,0,0,0,0,1,0,0,0,0,0,1,0⟩⟩,.vecC5,⟨1,3,2,4⟩),
   (⟨⟨1,1,1,2⟩,⟨1,2,3,4⟩,⟨0,0,0,0,0,1,0,0,0,1,0,0,0,0,0,1,0,0,1,0⟩⟩,.tyKlein,⟨1,2,3,4⟩),
   (⟨⟨1,1,1,2⟩,⟨1,3,2,4⟩,⟨0,0,0,0,1,0,0,1,0,1,0,0,0,0,0,1,0,0,1,0⟩⟩,.tyC4,⟨2,1,3,4⟩),
   (⟨⟨1,1,1,2⟩,⟨2,1,3,4⟩,⟨0,0,1,0,0,0,0,0,0,1,0,1,0,0,0,1,0,0,1,0⟩⟩,.tyC4,⟨1,3,2,4⟩),
   (⟨⟨1,1,1,2⟩,⟨3,2,1,4⟩,⟨0,1,0,0,0,0,0,0,0,1,0,0,0,1,0,1,0,0,1,0⟩⟩,.tyC4,⟨1,2,3,4⟩),
   (⟨⟨1,2,2,2⟩,⟨1,2,3,4⟩,⟨0,0,0,0,1,0,0,1,0,1,0,0,1,1,1,0,0,0,1,0⟩⟩,.repD14,⟨1,2,4,3⟩),
   (⟨⟨1,2,2,2⟩,⟨1,2,3,4⟩,⟨0,0,0,0,1,0,0,1,0,1,0,1,0,0,1,1,0,1,0,0⟩⟩,.repD14,⟨1,2,3,4⟩),
   (⟨⟨1,1,1,4⟩,⟨1,3,2,4⟩,⟨0,0,0,0,1,0,0,1,0,1,0,0,0,0,0,1,0,0,1,3⟩⟩,.repAffine20,⟨2,1,3,4⟩),
   (⟨⟨1,1,1,4⟩,⟨2,1,3,4⟩,⟨0,0,1,0,0,0,0,0,0,1,0,1,0,0,0,1,0,0,1,3⟩⟩,.repAffine20,⟨1,3,2,4⟩),
   (⟨⟨1,1,1,4⟩,⟨3,2,1,4⟩,⟨0,1,0,0,0,0,0,0,0,1,0,0,0,1,0,1,0,0,1,3⟩⟩,.repAffine20,⟨1,2,3,4⟩),
   (⟨⟨1,1,3,3⟩,⟨2,1,4,3⟩,⟨1,0,0,0,0,0,0,0,1,0,1,0,0,0,1,0,2,1,1,2⟩⟩,.repFrobenius21,⟨1,2,3,4⟩),
   (⟨⟨1,2,3,3⟩,⟨1,2,3,4⟩,⟨0,0,0,0,1,0,0,0,1,0,1,0,0,1,1,1,1,1,1,1⟩⟩,.repS4,⟨1,2,3,4⟩),
   (⟨⟨1,2,3,3⟩,⟨1,2,4,3⟩,⟨0,0,0,0,1,0,0,1,0,1,1,0,0,1,1,1,1,1,1,1⟩⟩,.lpr24,⟨1,2,3,4⟩),
   (⟨⟨3,3,4,5⟩,⟨1,2,3,4⟩,⟨1,0,0,1,0,1,1,1,1,1,1,0,1,1,1,1,1,1,2,2⟩⟩,.repA5,⟨1,2,3,4⟩)]

/-- These eight tensors are excluded by the integral Casimir. -/
def traceFailures : List Record :=
  [⟨⟨1,1,3,3⟩,⟨2,1,3,4⟩,⟨1,0,0,0,0,0,0,1,0,1,1,0,0,1,0,1,0,2,1,1⟩⟩,
   ⟨⟨1,1,3,3⟩,⟨2,1,3,4⟩,⟨1,0,0,0,0,0,0,1,0,1,1,0,0,1,0,1,1,1,2,0⟩⟩,
   ⟨⟨1,2,3,3⟩,⟨1,2,3,4⟩,⟨0,0,0,0,1,0,0,0,1,0,1,0,0,1,1,1,0,2,0,2⟩⟩,
   ⟨⟨1,2,3,3⟩,⟨1,2,3,4⟩,⟨0,0,0,0,1,0,0,0,1,0,1,0,0,1,1,1,2,0,2,0⟩⟩,
   ⟨⟨1,2,6,6⟩,⟨1,2,3,4⟩,⟨0,0,0,0,1,0,0,1,0,1,1,0,0,2,0,2,0,5,1,4⟩⟩,
   ⟨⟨1,2,6,6⟩,⟨1,2,3,4⟩,⟨0,0,0,0,1,0,0,1,0,1,1,0,0,2,0,2,1,4,2,3⟩⟩,
   ⟨⟨1,2,6,6⟩,⟨1,2,3,4⟩,⟨0,0,0,0,1,0,0,1,0,1,1,0,0,2,0,2,3,2,4,1⟩⟩,
   ⟨⟨1,2,6,6⟩,⟨1,2,3,4⟩,⟨0,0,0,0,1,0,0,1,0,1,1,0,0,2,0,2,4,1,5,0⟩⟩]

set_option backward.isDefEq.respectTransparency false in
/-- Residual numerical possibilities requiring categorical arguments.
Names refer to the candidate global dimension. -/
inductive Residual where
  | klein20 | dim48 | dim78 | dim110 | dim156 | dim240 | dim1806
  deriving DecidableEq, Fintype, Repr

def Residual.record : Residual → Record
  | .klein20 => ⟨⟨1,1,1,4⟩,⟨1,2,3,4⟩,⟨0,0,0,0,0,1,0,0,0,1,0,0,0,0,0,1,0,0,1,3⟩⟩
  | .dim48 => ⟨⟨1,1,3,6⟩,⟨2,1,3,4⟩,⟨1,0,0,0,0,0,0,1,0,1,1,0,0,1,0,1,2,0,3,4⟩⟩
  | .dim78 => ⟨⟨1,2,6,6⟩,⟨1,2,3,4⟩,⟨0,0,0,0,1,0,0,1,0,1,1,0,0,2,0,2,2,3,3,2⟩⟩
  | .dim110 => ⟨⟨1,2,2,10⟩,⟨1,2,3,4⟩,⟨0,0,0,0,1,0,0,1,0,1,0,1,0,1,0,2,0,0,2,9⟩⟩
  | .dim156 => ⟨⟨1,1,3,12⟩,⟨2,1,3,4⟩,⟨1,0,0,0,0,0,0,1,0,1,1,0,0,1,0,1,2,0,3,11⟩⟩
  | .dim240 => ⟨⟨1,2,3,15⟩,⟨1,2,3,4⟩,⟨0,0,0,0,1,0,0,1,0,1,1,0,0,2,0,2,1,0,3,14⟩⟩
  | .dim1806 => ⟨⟨1,2,6,42⟩,⟨1,2,3,4⟩,⟨0,0,0,0,1,0,0,1,0,1,1,0,0,2,0,2,5,0,6,41⟩⟩


/-- Thirty-four candidates before identifying relabelings and using codegrees. -/
def records : List Record :=
  assigned.map Prod.fst ++ traceFailures ++ Residual.enumList.map Residual.record

set_option maxHeartbeats 4000000 in
private theorem record_check :
    candidates.all (fun p => (solveProfile p).all records.contains) = true := by
  decide +kernel

theorem mem_records {p : Profile} {u : Flip} {x : Cube}
    (hp : p ∈ candidates) (hu : u ∈ flips) (dim : ∀ i, p.dims (u.atLabel i) = p.dims i)
    (hx : x ∈ solve p u) (laws : (x.rule u).Laws 0 u.atLabel) :
    Record.mk p u x ∈ records := by
  have test := List.all_eq_true.mp record_check p hp
  apply List.contains_iff_mem.mp
  refine List.all_eq_true.mp test _ (List.mem_flatMap.mpr ⟨u,hu,?_⟩)
  have ok : p.a = p.dims u.a ∧ p.b = p.dims u.b ∧ p.c = p.dims u.c ∧ p.d = p.dims u.d :=
    ⟨(dim 1).symm,(dim 2).symm,(dim 3).symm,(dim 4).symm⟩
  rw [ite_eq_left ok]
  exact List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨hx,necessary laws⟩,rfl⟩

end CatLib.RankFive.Integral
