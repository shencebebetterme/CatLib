/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Actions.Basic

/-! # The ten labeled integral actions in Theorem 6.1

Vertices are numbered in breadth-first order. The first three arrays give the
neighbor maps for colors `1, 2, 3` and the last array gives heights. In ranks
eight and sixteen we obtain the second triple by exchanging the endpoints.
-/

@[expose] public section

namespace CatLib.MoritaClassification.Actions

def rank2 : Triple 2 :=
  ⟨![![1, 0],
     ![1, 0],
     ![1, 0]],
   ![0, 1]⟩

def rank4 : Triple 4 :=
  ⟨![![1, 0, 3, 2],
     ![2, 3, 0, 1],
     ![1, 0, 3, 2]],
   ![0, 1, 1, 0]⟩

def rank6 : Triple 6 :=
  ⟨![![1, 0, 4, 5, 2, 3],
     ![2, 3, 0, 1, 5, 4],
     ![1, 0, 4, 5, 2, 3]],
   ![0, 1, 1, 2, 2, 3]⟩

def rank8 : Triple 8 :=
  ⟨![![1, 0, 3, 2, 6, 7, 4, 5],
     ![1, 0, 4, 5, 2, 3, 7, 6],
     ![2, 3, 0, 1, 5, 4, 7, 6]],
   ![0, 1, 1, 2, 2, 3, 3, 4]⟩

def rank10 : Triple 10 :=
  ⟨![![1, 0, 6, 5, 8, 3, 2, 9, 4, 7],
     ![2, 4, 0, 7, 1, 9, 8, 3, 6, 5],
     ![3, 5, 6, 0, 9, 1, 2, 8, 7, 4]],
   ![0, 1, 1, 1, 2, 2, 2, 2, 3, 1]⟩

def rank12 : Triple 12 :=
  ⟨![![1, 0, 4, 6, 2, 8, 3, 9, 5, 7, 11, 10],
     ![2, 3, 0, 1, 6, 7, 4, 5, 10, 11, 8, 9],
     ![1, 0, 5, 7, 8, 2, 9, 3, 4, 6, 11, 10]],
   ![0, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 5]⟩

def rank16 : Triple 16 :=
  ⟨![![1, 0, 4, 5, 2, 3, 8, 11, 6, 13, 14, 7, 15, 9, 10, 12],
     ![2, 4, 0, 7, 1, 9, 10, 3, 12, 5, 6, 13, 8, 11, 15, 14],
     ![3, 5, 6, 0, 8, 1, 2, 10, 4, 12, 7, 14, 9, 15, 11, 13]],
   ![0, 1, 1, 1, 0, 2, 2, 2, 1, 3, 3, 3, 2, 4, 4, 3]⟩

def rank24 : Triple 24 :=
  ⟨![![1, 0, 6, 5, 9, 3, 2, 12, 14, 4, 15, 17, 7, 19, 8, 10, 21, 11, 22, 13, 23, 16, 18, 20],
     ![2, 4, 0, 8, 1, 11, 9, 13, 3, 6, 16, 5, 18, 7, 17, 20, 10, 14, 12, 22, 15, 23, 19, 21],
     ![3, 5, 7, 0, 10, 1, 12, 2, 13, 15, 4, 16, 6, 8, 19, 9, 11, 21, 20, 14, 18, 17, 23, 22]],
   ![0, 1, 1, 1, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 4, 4, 4, 4, 4, 5, 5, 5, 6]⟩

/-- The rows of the action table, keeping the two endpoint choices separate. -/
inductive Model
  | r2 | r4 | r6 | r8 | r8' | r10 | r12 | r16 | r16' | r24
  deriving DecidableEq

namespace Model

def rank : Model → ℕ
  | .r2 => 2
  | .r4 => 4
  | .r6 => 6
  | .r8 | .r8' => 8
  | .r10 => 10
  | .r12 => 12
  | .r16 | .r16' => 16
  | .r24 => 24

def triple : (r : Model) → Triple r.rank
  | .r2 => rank2
  | .r4 => rank4
  | .r6 => rank6
  | .r8 => rank8
  | .r8' => rank8.exchange
  | .r10 => rank10
  | .r12 => rank12
  | .r16 => rank16
  | .r16' => rank16.exchange
  | .r24 => rank24

/-- The `q` column of Theorem 6.1. -/
def q : Model → ℕ
  | .r2 | .r4 | .r6 => 0
  | .r8 | .r8' | .r10 | .r12 => 2
  | .r16 | .r16' => 4
  | .r24 => 6

variable (r : Model)

theorem matching : r.triple.Matching := by cases r <;> decide +kernel

theorem connected : r.triple.Connected := by
  apply r.triple.connected r.matching
  cases r <;> decide +kernel

theorem symmetric (c : Color) :
    (r.triple.N c).transpose = r.triple.N c := r.triple.symmetric r.matching c

theorem quadratic (c : Color) :
    r.triple.N c * r.triple.N c = 1 + r.triple.N c := r.triple.quadratic r.matching c

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem braids : r.triple.Braids := by
  apply r.triple.braids
  cases r <;> decide +kernel

theorem square_count : r.triple.squares = r.q := by cases r <;> decide +kernel

/-- The only two repeated ranks are separated by the diagonal of
`N₁ N₂ N₁` at vertices with no loops. -/
theorem isomorphic_iff (s : Model) : r.triple.Isomorphic s.triple ↔ r = s := by
  constructor
  · intro h
    have e : r.rank = s.rank := by
      obtain ⟨e, _⟩ := h
      simpa using Fintype.card_congr e
    have p := r.triple.supports121_congr h
    revert e p
    cases r <;> cases s <;> decide +kernel
  · rintro rfl
    exact ⟨Equiv.refl _, fun _ _ _ => rfl⟩

theorem exchange_eight : r8.triple.exchange = r8'.triple := rfl

theorem exchange_sixteen : r16.triple.exchange = r16'.triple := rfl

end Model

end CatLib.MoritaClassification.Actions
