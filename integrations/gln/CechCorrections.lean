/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 10:00:32 +08:00
-/
import integrations.gln.FractionSections

/-! # Computing a correction on each chart from vanishing of first cohomology -/

noncomputable section
open Function Set ProjSpaceCech
open CatLib.Frobenius.External.Companion.Specialization
namespace CatLib.Frobenius.Gln.Sections
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}
    {w : Fin (n+1) → K} {I J : Finset (Fin (n+1))}

namespace Pieces

variable (L : Pieces k w)

theorem boundary (zero : Subsingleton (L.graded.H 1))
    (x : L.graded.cochain 1) (h : L.graded.d 1 x = 0) :
    ∃ y, L.graded.d 0 y = x := by
  let M := (LinearMap.range (L.graded.d 0)).comap (LinearMap.ker (L.graded.d 1)).subtype
  have sub : Subsingleton ((LinearMap.ker (L.graded.d 1)) ⧸ M) := zero
  have e := sub.elim (Submodule.Quotient.mk (p := M) (⟨x,h⟩ : LinearMap.ker (L.graded.d 1))) 0
  exact (Submodule.Quotient.mk_eq_zero M).mp e

theorem face_value {i : ℕ} (s : Idx n (i+1)) (j : Fin (i+2)) (x : L.graded.cochain i) :
    L.value (Idx.img n s) (L.graded.faceRes s j (x (Idx.face n s j))) =
      L.value (Idx.img n (Idx.face n s j)) (x (Idx.face n s j)) :=
  L.value_incl _ _

theorem cycle (x : L.graded.cochain 1) (b : Fin (n+1) → K)
    (o : ∀ s, L.value (Idx.img n s) (x s) = b (s.1 0) - b (s.1 1)) :
    L.graded.d 1 x = 0 := by
  funext s
  apply L.injective
  rw [GradedModule.d_apply]
  simp only [Pi.zero_apply,map_zero,Fin.sum_univ_succ,Finset.univ_eq_empty,
    Finset.sum_empty,map_add,map_smul,L.face_value,o]
  change (-1:k)^0 • (b (s.1 1) - b (s.1 2)) + ((-1:k)^1 • (b (s.1 0) - b (s.1 2))
      + ((-1:k)^2 • (b (s.1 0) - b (s.1 1)) + 0)) = 0
  simp

def point (i : Fin (n+1)) : Idx n 0 := ⟨fun _ => i,by intro a b h; omega⟩

theorem point_eq (s : Idx n 0) : s = point (s.1 0) :=
  Subtype.ext (funext fun i => congrArg s.val (show i = 0 by omega))

theorem glue (b : Fin (n+1) → K) (y : L.graded.cochain 0)
    (h : ∀ s, L.value (Idx.img n s) (L.graded.d 0 y s) = b (s.1 0) - b (s.1 1)) :
    ∃ a : K, ∀ i, a - b i = L.value (Idx.img n (point i)) (y (point i)) := by
  let v i := L.value (Idx.img n (point i)) (y (point i))
  refine ⟨b 0 + v 0,fun i => ?_⟩
  by_cases hi : i = 0
  · subst i; exact add_sub_cancel_left _ _
  let s : Idx n 1 := ⟨![0,i],by
    intro a c u
    fin_cases a <;> fin_cases c <;> first | exact Fin.pos_of_ne_zero hi | (exfalso; revert u; decide)⟩
  specialize h s
  rw [GradedModule.d_apply] at h
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,map_add,map_zero,
    map_smul,L.face_value] at h
  rw [point_eq (Idx.face n s 0),point_eq (Idx.face n s (Fin.succ 0))] at h
  change (-1:k)^0 • v i + ((-1:k)^1 • v 0 + 0) = b 0 - b i at h
  simp only [pow_zero,one_smul,pow_one,neg_smul,add_zero] at h
  change b 0 + v 0 - b i = v i
  linear_combination -h

theorem correct (zero : Subsingleton (L.graded.H 1))
    (b : Fin (n+1) → K) (h : ∀ s : Idx n 1,
      ∃ x, L.value (Idx.img n s) x = b (s.1 0) - b (s.1 1)) :
    ∃ a : K, ∀ i, ∃ x, L.value (Idx.img n (point i)) x = a - b i := by
  choose x o using h
  obtain ⟨y,ey⟩ := L.boundary zero x (L.cycle x b o)
  obtain ⟨a,ha⟩ := L.glue b y (by rw [ey]; exact o)
  exact ⟨a,fun i => ⟨_,(ha i).symm⟩⟩

end Pieces

end CatLib.Frobenius.Gln.Sections
