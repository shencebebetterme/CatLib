/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:18:20 +08:00
-/
module

public import CatLib.Modular.WZW.TypeASummand
import Mathlib.Tactic

/-! # Vector graph for the level-four A₃ alcove -/

@[expose] public section
namespace CatLib.WZW.SpecialLinearFour
abbrev typeA := DynkinType.A 3 (by decide)
abbrev Label := Weight typeA 4
abbrev empty : Label := Weight.vacuum typeA 4

def vector : Label := TypeA.exterior (n := 3) (k := 4) (by decide) (by decide) 1
def wedge : Label := ⟨![0,1,0], by decide⟩
def sym : Label := ⟨![2,0,0], by decide⟩
def rho : Label := ⟨![1,1,1], by decide⟩
def current : Label := ⟨![4,0,0], by decide⟩
def boson : Label := ⟨![0,4,0], by decide⟩
def adjointWeight : Label := ⟨![2,1,0], by decide⟩
def adjointComplement : Label := ⟨![0,1,2], by decide⟩

theorem level (a : Label) : a.val 0 + a.val 1 + a.val 2 ≤ 4 := by
  simpa [typeA,DynkinType.level,DynkinType.comark,DynkinType.rank,Fin.sum_univ_three] using a.property

def rotate (a : Label) : Label :=
  ⟨![4 - (a.val 0 + a.val 1 + a.val 2), a.val 0, a.val 1], by
    simp [typeA,DynkinType.level,DynkinType.comark,DynkinType.rank,Fin.sum_univ_three]
    have := level a
    omega⟩

def code (a : Label) : ℕ := 100 * a.val 0 + 10 * a.val 1 + a.val 2

def Adj (a b : Label) : Prop := code b = code a + 100 ∨ code a = code b + 90 ∨
  code a = code b + 9 ∨ code a = code b + 1

instance (a b : Label) : Decidable (Adj a b) := by unfold Adj; infer_instance

def neighbors (a : Label) := Finset.univ.filter (Adj a)

set_option maxHeartbeats 5500000 in
theorem step_iff : ∀ a b : Label,
    (∃ j : Fin 4, b.degree = a.degree + TypeA.eps j) ↔ Adj a b := by decide +kernel

theorem rank : Fintype.card Label = 35 := by decide +kernel

theorem adj_rotate : ∀ a b, Adj (rotate a) (rotate b) ↔ Adj a b := by decide +kernel
theorem rotate_four : ∀ a, rotate (rotate (rotate (rotate a))) = a := by decide +kernel

namespace Spin
abbrev I := Fin 4
def nb : I → Label := ![⟨![2,1,1],by decide⟩,⟨![0,2,1],by decide⟩,
  ⟨![1,0,2],by decide⟩,⟨![1,1,0],by decide⟩]
theorem nb_inj : Function.Injective nb :=
  fun i j => (show ∀ i j, nb i = nb j → i = j by decide +kernel) i j
theorem adj_rho : ∀ a, Adj rho a ↔ ∃ i, nb i = a := by decide +kernel
theorem adj_vector : ∀ a, Adj vector a ↔ a = wedge ∨ a = sym := by decide +kernel

end Spin
end CatLib.WZW.SpecialLinearFour
