/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 03:59:14 +08:00
-/
module

public import CatLib.GroupTheory.AbelianTraceKernel
public import CatLib.GroupTheory.ScalarTwoCocycles
public import CatLib.GroupTheory.SymmetricMultiplier

/-! # Second cohomology of finite abelian groups by alternating bicharacters -/

@[expose] public section
noncomputable section
namespace CatLib
open AbelianThreeCocycle
universe u
variable (G A : Type u) [CommGroup G] [CommGroup A]

def alternatingPairs : Subgroup (G →* G →* A) where
  carrier := {b | ∀ x, b x x = 1}
  one_mem' _ := rfl
  mul_mem' {f g} h t x := by simp [h x,t x]
  inv_mem' {f} h x := by simp [h x]

namespace ScalarCocycle
variable {G A}

def pairing (j : scalarCocycles G A) : alternatingPairs G A := by
  let c := boundary G A j.val
  have h : Laws c.val.1 c.val.2 := c.property
  have triv (x y z : G) : c.val.1 x y z = 1 :=
    ((mem_iff.mp j.property x y z).trans (one_mul _)).symm
  have right (x y z : G) : c.val.2 x (y*z) = c.val.2 x y * c.val.2 x z := by
    simpa [triv,mul_comm] using h.hexagon_right x y z
  have left (x y z : G) : c.val.2 (x*y) z = c.val.2 x z * c.val.2 y z := by
    simpa [triv] using h.hexagon_left x y z
  exact ⟨MonoidHom.mk' (fun x => MonoidHom.mk' (c.val.2 x) (right x))
    (fun x y => MonoidHom.ext (left x y)),fun x => div_self' (j.val x x)⟩

theorem pairing_apply (j : scalarCocycles G A) (x y : G) :
    (pairing j).val x y = j.val y x / j.val x y := rfl

theorem pairing_eq_iff [RootableBy A ℕ] (j l : scalarCocycles G A) :
    pairing j = pairing l ↔ classes G A j = classes G A l := by
  suffices h : ∀ r : scalarCocycles G A, (∀ x y, r.val x y = r.val y x) ↔
      classes G A r = 1 by
    rw [← div_eq_one (a := classes G A j),← map_div,← h]
    constructor
    · intro t x y
      have e := congrArg (fun c : alternatingPairs G A => c.val y x) t
      change j.val x y / j.val y x = l.val x y / l.val y x at e
      change j.val x y / l.val x y = j.val y x / l.val y x
      rw [← div_eq_one,div_div_div_comm,e,div_self']
    · intro t
      apply Subtype.ext
      refine MonoidHom.ext fun x => MonoidHom.ext fun y => ?_
      rw [pairing_apply,pairing_apply,← div_eq_one,div_div_div_comm,
        show j.val y x / l.val y x = j.val x y / l.val x y from t y x,div_self']
  intro r
  rw [classes_one_iff]
  constructor
  · intro symm
    obtain ⟨f,hf⟩ := exists_gauge_of_symmetric r.val (fun x y z =>
      (mul_comm _ _).trans (law r x y z)) symm
    refine ⟨f⁻¹,fun x y => ?_⟩
    simp only [hf,Pi.inv_apply,div_eq_mul_inv,mul_inv]
    rw [mul_right_comm,mul_inv_cancel,one_mul]
  · rintro ⟨s,h⟩ x y
    exact mul_right_cancel ((h x y).trans (by rw [mul_comm x y,mul_comm (s x),h]))

theorem pairing_surjective [Finite G] : Function.Surjective (pairing (G := G) (A := A)) := by
  intro c
  obtain ⟨b,e⟩ := alternating_commutator c.val c.property
  let j : scalarCocycles G A := ⟨fun x y => b x y, by
    intro x y z
    change b (x*y) z * b x y = b y z * b x (y*z)
    simp only [map_mul,MonoidHom.mul_apply]
    simp only [mul_comm,mul_left_comm]⟩
  exact ⟨j,Subtype.ext (MonoidHom.ext fun x => MonoidHom.ext fun y => (e x y).symm)⟩

variable (G A) [Finite G] [RootableBy A ℕ]

/-- The commutator of a factor set classifies H² for divisible coefficients. -/
def alternatingEquiv : ScalarH2 G A ≃* alternatingPairs G A := by
  let r := Function.surjInv (classes_surjective (G := G) (A := A))
  have hr (x : ScalarH2 G A) : classes G A (r x) = x :=
    Function.surjInv_eq classes_surjective x
  let e : ScalarH2 G A ≃ alternatingPairs G A := Equiv.ofBijective (fun x => pairing (r x)) (by
    constructor
    · intro x y h
      exact (hr x).symm.trans (((pairing_eq_iff _ _).mp h).trans (hr y))
    · intro c
      obtain ⟨j,rfl⟩ := pairing_surjective c
      exact ⟨_,(pairing_eq_iff _ _).mpr (hr (classes G A j))⟩)
  refine MulEquiv.mk' e fun x y => ?_
  change pairing (r (x*y)) = pairing (r x) * pairing (r y)
  rw [(pairing_eq_iff (r (x*y)) (r x * r y)).mpr (by rw [map_mul,hr,hr,hr])]
  exact Subtype.ext (MonoidHom.ext fun a => MonoidHom.ext fun b => div_mul_div_comm _ _ _ _ |>.symm)

end ScalarCocycle
end CatLib
