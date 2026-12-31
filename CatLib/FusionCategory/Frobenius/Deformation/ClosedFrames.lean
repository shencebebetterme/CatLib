/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 04:57:49 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.GeneratorCoordinates

/-! # Polynomial equations for framed representations
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

open Axes Module Growth.Torus
variable {G D R S T : Type} [Group G] [Fintype D] [DecidableEq D]
    [CommRing R] [CommRing S] [CommRing T] {b : D → G} {o : D}
    {A : Representation ℂ G (D → ℂ)}
variable [Group.FG G] {B : MRep G D R}
variable {x : Indices G D → ℂ} {y : Indices G D → R}

/-- Equations valid at every complex point with the given frame. -/
def Equations (b : D → G) (o : D) (y : Indices G D → R) : Prop :=
  ∀ p : Poly (Indices G D), (∀ A : MRep G D ℂ, Based b o A → atPoint (encode A) p = 0) →
    atPoint y p = 0

theorem Based.equations {A : MRep G D ℂ} (a : Based b o A) : Equations b o (encode A) :=
  fun _ e => e A a

theorem Equations.specialize (a : Equations b o x) (t : Specializes x y) : Equations b o y :=
  fun p e => t p (a p e)

namespace Equations

theorem transfer (a : Equations b o y) (p q : Poly (Indices G D))
    (h : ∀ A : MRep G D ℂ, Based b o A → atPoint (encode A) p = atPoint (encode A) q) :
    atPoint y p = atPoint y q := by
  rw [← sub_eq_zero,← map_sub]
  exact a _ (fun A u => by rw [map_sub,h A u,sub_self])

theorem matrices (a : Equations b o y) (P Q : Matrix D D (Poly (Indices G D)))
    (h : ∀ A : MRep G D ℂ, Based b o A →
      (atPoint (encode A)).mapMatrix P = (atPoint (encode A)).mapMatrix Q) :
    (atPoint y).mapMatrix P = (atPoint y).mapMatrix Q :=
  Matrix.ext fun i j => a.transfer (P i j) (Q i j) fun A u => Matrix.ext_iff.mpr (h A u) i j

def lift (a : Equations b o y) : MRep G D R where
  toFun g := (atPoint y).mapMatrix (W D g)
  map_one' := by
    rw [← map_one (atPoint y).mapMatrix]
    exact a.matrices _ _ fun A _ => by rw [read_word,map_one,map_one]
  map_mul' g h := by
    rw [← map_mul]
    exact a.matrices _ _ fun A _ => by rw [map_mul,read_word,read_word,read_word,map_mul]

theorem encode_lift (a : Equations b o y) : encode a.lift = y := by
  funext i
  apply Eq.trans _ (atPoint_X y i)
  refine a.transfer (W D i.1.val i.2.1 i.2.2) (.X i) (fun A _ => ?_)
  rw [atPoint_X]
  exact Matrix.ext_iff.mpr (read_word A i.1.val) i.2.1 i.2.2

theorem based (a : Equations b o y) [Nontrivial R] : Based b o a.lift := by
  refine ⟨?_,fun i j => ?_,fun g => ?_⟩
  · by_contra t
    have h := a 1 (fun A u => False.elim (t u.unit))
    exact one_ne_zero ((map_one _).symm.trans h)
  · have h := a.transfer (W D (b i) j o) ((1 : Matrix D D (Poly (Indices G D))) j i)
      (fun A u => ?_)
    · exact h.trans (Matrix.ext_iff.mpr (map_one (atPoint y).mapMatrix) j i)
    exact (Matrix.ext_iff.mpr (read_word A (b i)) j o).trans ((u.action i j).trans
      (Matrix.ext_iff.mpr (map_one (atPoint (encode A)).mapMatrix) j i).symm)
  · let P := ∑ i, W D g i o • W D (b i)
    have ev {K : Type} [CommRing K] (z : Indices G D → K) :
        (atPoint z).mapMatrix P = ∑ i, (atPoint z).mapMatrix (W D g) i o •
          (atPoint z).mapMatrix (W D (b i)) := by
      unfold P
      simp only [map_sum,map_smul_matrix]
      rfl
    have t := a.matrices (W D g) P fun A u => by
      simp only [ev,read_word]
      exact u.expansion g
    exact t.trans (ev y)

theorem stable (b : D → G) (o : D) : Stable (Equations (R := ℂ) b o) := by
  intro z
  by_cases a : Equations b o z
  · exact (near_specializes z).mono fun _ t => iff_of_true (a.specialize t) a
  have c := a
  unfold Equations at c
  push Not at c
  obtain ⟨p,h,k⟩ := c
  exact (near_open k).mono fun _ t => iff_of_false (fun e => t (e p h)) a

end Equations
end CatLib.Frobenius.Deformation
