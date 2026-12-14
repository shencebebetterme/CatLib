module

public import CatLib.FusionCategory.Frobenius.DiskCommute

/-! # Moving a disk to the far end of the word

Conjugation by one cycle increases the generator index by one away
from the wrapping generator. This identifies the two embeddings on
full twists without assuming closure of the twist family under padding
on the left.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Disk
open ArtinBraid BraidPadding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {n : ℕ}

def cycle : (n : ℕ) → GroupOn (n+1)
  | 0 => 1
  | n+1 => generator (n+2) ⟨0,by omega⟩ * addStrand (n+1) (cycle n)

private theorem adjacent' (i j : Fin (n-1)) (h : i.val+1 = j.val) :
    generator n i * generator n j * generator n i =
    generator n j * generator n i * generator n j := by
  have e := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := {r | Relation n r})
    (x := FreeGroup.of i * FreeGroup.of j * FreeGroup.of i)
    (y := FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)
    (Relation.adjacent i j h.symm)
  simpa only [generator,PresentedGroup.of,map_mul] using e

theorem cycle_step (i : Fin (n+1-1)) (hi : i.val+1 < n) :
    cycle n * generator (n+1) i = generator (n+1) ⟨i.val+1,by omega⟩ * cycle n := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨i,h⟩ := i
    cases i with
    | zero =>
      cases n with
      | zero => omega
      | succ n =>
        let x := generator (n+3) ⟨0,by omega⟩
        let y := generator (n+3) ⟨1,by omega⟩
        let z := addStrand (n+2) (addStrand (n+1) (cycle n))
        have hc : Commute x z := by
          refine commute_all _ ((addStrand _).comp (addStrand _)) ?_ (cycle n)
          intro k
          simp only [MonoidHom.comp_apply,addStrand_generator]
          exact separated _ _ (by simp [BraidPadding.shift])
        have ha : x*y*x = y*x*y := adjacent' _ _ rfl
        rw [cycle,cycle,map_mul,addStrand_generator]
        change x*(y*z)*x = y*(x*(y*z))
        rw [← mul_assoc x y,mul_assoc (x*y),hc.symm.eq,← mul_assoc,ha]
        simp only [mul_assoc]
    | succ i =>
      change i+1+1 < n+1 at hi
      let k : Fin (n+1-1) := ⟨i,by omega⟩
      have hh := congrArg (addStrand (n+1)) (ih k (by simp only [k]; omega))
      rw [map_mul,map_mul,addStrand_generator,addStrand_generator] at hh
      let j : Fin (n+2-1) := ⟨i+2,by omega⟩
      have hfar := separated (n := n+2) ⟨0,by omega⟩ j (by simp only [j]; omega)
      rw [cycle]
      rw [mul_assoc]
      exact (congrArg (generator (n+2) ⟨0,by omega⟩ * ·) hh).trans (by
        change _ * (generator (n+2) j * _) = _
        rw [← mul_assoc,hfar.eq,mul_assoc])

theorem cycle_power (i : Fin (n+1-1)) (k : ℕ) (hi : i.val+k < n) :
    cycle n ^ k * generator (n+1) i =
    generator (n+1) ⟨i.val+k,by omega⟩ * cycle n ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_assoc,ih (by omega),← mul_assoc,
      cycle_step _ (by simp only; omega),mul_assoc]
    rfl

end CatLib.Frobenius.Disk
