/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 03:03:03 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.LeadingModes

/-! # Linear independence from positive logarithmic slopes

Apply a first-order operator annihilating one summand. The other
coefficients survive by strict growth of their leading modes.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth.Torus
open Module Filter Topology Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 670000

open Polynomial
variable {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
  {x y : ℂ} {u v : Samples} {P Q : ℂ[X]}

  {a b : OrderValue} {A B D : OrderValue → Prop}

variable {I : Type*} {F L : I → Samples}

theorem eliminate (d : ∀ i, Slope κ (F i) (F i * L i))
    (p : ∀ i, L i ∈ positive κ) (inj : Injective L)
    (nz : ∀ i j, F i j ≠ 0) (s : Finset I) (g : I → Samples)
    (gp : ∀ i ∈ s, g i ∈ regular κ) (gn : ∀ i ∈ s, g i ≠ 0)
    (ne : s.Nonempty) : ∑ i ∈ s, g i * F i ≠ 0 := by
  induction s using Finset.induction_on generalizing g with
  | empty => exact (Finset.not_nonempty_empty ne).elim
  | insert i s hi ih =>
    intro e
    by_cases es : s = ∅
    · rw [Finset.sum_insert hi,es,Finset.sum_empty,add_zero] at e
      apply gn i (Finset.mem_insert_self ..)
      ext1 j
      exact (mul_eq_zero.mp (congrFun e j : g i j * F i j = 0)).resolve_right (nz i j)
    have r (j) : ∃ v, j ∈ insert i s → Slope κ (g j) v := by
      by_cases hj : j ∈ insert i s
      · obtain ⟨v,_,w⟩ := modes_slope (gp j hj)
        exact ⟨v,fun _ => w⟩
      · exact ⟨0,fun e => (hj e).elim⟩
    choose v dv using r
    let w j := g i * g j * (L j - L i) + (g i * v j - v i * g j)
    have is : i ∈ insert i s := Finset.mem_insert_self ..
    have js j (hj : j ∈ s) : j ∈ insert i s := Finset.mem_insert_of_mem hj
    have wp (j) (hj : j ∈ s) : w j ∈ regular κ :=
      Submodule.add_mem _
        (mul_regular (mul_regular (gp i is) (gp j (js j hj)))
          (positive_regular (Submodule.sub_mem _ (p j) (p i))))
        (Submodule.sub_mem _
          (mul_regular (gp i is) (slope_mem (gp j (js j hj)) (dv j (js j hj))))
          (mul_regular (slope_mem (gp i is) (dv i is)) (gp j (js j hj))))
    have wn (j) (hj : j ∈ s) : w j ≠ 0 :=
      survives (gp i is) (gp j (js j hj)) (Submodule.sub_mem _ (p j) (p i))
        (gn i is) (gn j (js j hj)) (fun l => hi (inj (sub_eq_zero.mp l) ▸ hj))
        (dv i is) (dv j (js j hj))
    apply ih w wp wn (Finset.nonempty_iff_ne_empty.mpr es)
    have t : Slope κ (∑ j ∈ insert i s, g j * F j)
        (∑ j ∈ insert i s, (v j * F j + g j * (F j * L j))) :=
      Slope.sum _ (fun j hj => (dv j hj).mul (d j))
    rw [e] at t
    have a := t.unique Slope.zero
    have z : (∑ j ∈ insert i s, w j * F j) = 0 := by
      calc
        _ = g i * (∑ j ∈ insert i s, (v j * F j + g j * (F j * L j))) -
            (v i + g i * L i) * (∑ j ∈ insert i s, g j * F j) := by
          rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => by dsimp only [w]; ring
        _ = 0 := by rw [a,e,mul_zero,mul_zero,sub_zero]
    rw [Finset.sum_insert hi,show w i = 0 by dsimp only [w]; ring,zero_mul,zero_add] at z
    exact z

theorem independence (d : ∀ i, Slope κ (F i) (F i * L i))
    (p : ∀ i, L i ∈ positive κ) (inj : Injective L)
    (nz : ∀ i j, F i j ≠ 0) : LinearIndependent ℂ F := by
  apply linearIndependent_iff'.mpr
  intro s g e i hi
  by_contra gi
  let t := s.filter fun j => g j ≠ 0
  have ti : i ∈ t := Finset.mem_filter.mpr ⟨hi,gi⟩
  apply eliminate d p inj nz t (fun j _ => g j) (fun j _ => const_regular _)
    (fun j h q => (Finset.mem_filter.mp h).2 (congrFun q 0)) ⟨i,ti⟩
  change (∑ j ∈ t, g j • F j) = 0
  refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).trans e
  intro j hj hj'
  have z : g j = 0 := by by_contra k; exact hj' (Finset.mem_filter.mpr ⟨hj,k⟩)
  rw [z,zero_smul]

end CatLib.Frobenius.Growth.Torus
