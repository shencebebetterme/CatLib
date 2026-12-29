/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:57:04 +08:00
-/
module

public import CatLib.Classification.RankFive.Integral.Branching
public import CatLib.FusionRing.Table.Laws
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.BigOperators.Fin

/-! # Symmetric tensor coordinates of a commutative fusion table -/

@[expose] public section
namespace CatLib.RankFive.Integral
set_option maxHeartbeats 1000000

/-- A labelled table is determined by its duality and the twenty entries
with nondecreasing nonunit indices. -/
def Cube.read (u : Flip) (t : FusionTable 5) : Cube :=
  ⟨t 1 1 (u.atLabel 1), t 1 1 (u.atLabel 2), t 1 1 (u.atLabel 3), t 1 1 (u.atLabel 4),
   t 1 2 (u.atLabel 2), t 1 2 (u.atLabel 3), t 1 2 (u.atLabel 4),
   t 1 3 (u.atLabel 3), t 1 3 (u.atLabel 4),
   t 1 4 (u.atLabel 4),
   t 2 2 (u.atLabel 2), t 2 2 (u.atLabel 3), t 2 2 (u.atLabel 4),
   t 2 3 (u.atLabel 3), t 2 3 (u.atLabel 4),
   t 2 4 (u.atLabel 4),
   t 3 3 (u.atLabel 3), t 3 3 (u.atLabel 4),
   t 3 4 (u.atLabel 4),
   t 4 4 (u.atLabel 4)⟩

/-- Symmetric extension on the nonunit labels, with zero padding. -/
def Cube.body (x : Cube) : FusionTable 5 :=
  ![0,
    ![0,
      ![0, x.t111, x.t112, x.t113, x.t114],
      ![0, x.t112, x.t122, x.t123, x.t124],
      ![0, x.t113, x.t123, x.t133, x.t134],
      ![0, x.t114, x.t124, x.t134, x.t144]],
    ![0,
      ![0, x.t112, x.t122, x.t123, x.t124],
      ![0, x.t122, x.t222, x.t223, x.t224],
      ![0, x.t123, x.t223, x.t233, x.t234],
      ![0, x.t124, x.t224, x.t234, x.t244]],
    ![0,
      ![0, x.t113, x.t123, x.t133, x.t134],
      ![0, x.t123, x.t223, x.t233, x.t234],
      ![0, x.t133, x.t233, x.t333, x.t334],
      ![0, x.t134, x.t234, x.t334, x.t344]],
    ![0,
      ![0, x.t114, x.t124, x.t134, x.t144],
      ![0, x.t124, x.t224, x.t234, x.t244],
      ![0, x.t134, x.t234, x.t334, x.t344],
      ![0, x.t144, x.t244, x.t344, x.t444]]]

def Cube.tensor (x : Cube) (u : Flip) (i j k : Fin 5) : ℕ :=
  if i = 0 then u.unit k j
  else if j = 0 then u.unit k i
  else if k = 0 then u.unit i j
  else x.body i j k

def Cube.rule (x : Cube) (u : Flip) : FusionTable 5 :=
  fun i j k => x.tensor u i j (u.atLabel k)

variable {u : Flip} {t : FusionTable 5} (laws : t.Laws 0 u.atLabel)
    (comm : ∀ i j k, t i j k = t j i k)

include laws comm

theorem tensor_read (i j k : Fin 5) :
    (Cube.read u t).tensor u i j k = t i j (u.atLabel k) := by
  unfold Cube.tensor
  split
  · subst i
    rw [laws.leftUnit]
    simp [Flip.unit,eq_comm]
  split
  · subst j
    rw [laws.rightUnit]
    simp [Flip.unit,eq_comm]
  split
  · subst k
    exact (laws.coeff_unit i j).symm
  let r (a b c) := t a b (u.atLabel c)
  have ab (a b c) : r a b c = r b a c := comm a b _
  have bc (a b c) : r a b c = r a c b :=
    (laws.coeff_cyclic a b c).trans
      ((comm b c _).trans (laws.coeff_cyclic a c b).symm)
  have cab (a b c) : r a b c = r c a b := (laws.coeff_cyclic c a b).symm
  have bca (a b c) : r a b c = r b c a := laws.coeff_cyclic a b c
  have cba (a b c) : r a b c = r c b a := (bca a b c).trans (ab b c a)
  fin_cases i <;> try contradiction
  all_goals fin_cases j <;> try contradiction
  all_goals fin_cases k <;> try contradiction
  all_goals
    symm
    first | rfl | exact ab _ _ _ | exact bc _ _ _ | exact cab _ _ _ |
      exact bca _ _ _ | exact cba _ _ _

theorem rule_read : (Cube.read u t).rule u = t := by
  funext i j k
  unfold Cube.rule
  rw [tensor_read laws comm,laws.dual_involutive]

theorem fits_read (p : Profile) (dual : ∀ i, p.dims (u.atLabel i) = p.dims i)
    (mul : ∀ i j, p.dims i * p.dims j = ∑ k, t i j k * p.dims k) :
    Fits p u (Cube.read u t) := by
  let e := Equiv.ofBijective u.atLabel (Function.Involutive.bijective laws.dual_involutive)
  have eq (i j : Fin 5) : p.dims i * p.dims j =
      ∑ k, p.dims k * (Cube.read u t).tensor u i j k := by
    rw [mul, ← Equiv.sum_comp e (fun k => t i j k * p.dims k)]
    apply Finset.sum_congr rfl
    intro k _
    change t i j (u.atLabel k) * p.dims (u.atLabel k) = _
    rw [dual,tensor_read laws comm,mul_comm]
  simp only [Fin.sum_univ_succ, ← add_assoc] at eq
  have unit : p.dims 0 = 1 := rfl
  simp only [unit,one_mul] at eq
  exact ⟨eq 1 1,eq 1 2,eq 1 3,eq 1 4,eq 2 2,eq 2 3,eq 2 4,eq 3 3,eq 3 4,eq 4 4⟩

end CatLib.RankFive.Integral
