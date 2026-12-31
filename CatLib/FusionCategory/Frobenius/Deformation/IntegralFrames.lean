/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 04:42:57 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.WitnessMinors

/-! # Coordinate systems for the linear tests
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 680000


open Module

/-- A pair of finite spanning families with integral evaluation matrix.
The models below have only zeroes and ones in the pairing. -/
class Axes (X : Type) [AddCommGroup X] [Module ℂ X] where
  idx : Type
  fin : Fintype idx
  vec : idx → X
  coord : idx → Dual ℂ X
  integral : ∀ i j, coord i (vec j) = 0 ∨ coord i (vec j) = 1
  total : ∀ v, ∑ i, coord i v • vec i = v

namespace Axes

attribute [instance_reducible, instance] fin
variable {X Y : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [Axes X] [Axes Y]

theorem inj : Injective (LinearMap.pi (coord (X := X))) := by
  intro a b h
  have e (i : idx X) : coord i a = coord i b := congrFun h i
  exact (total a).symm.trans (by simp_rw [e]; exact total b)

theorem span : Submodule.span ℂ (range (vec (X := X))) = ⊤ := by
  apply top_unique
  intro v _
  rw [← total v]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self _))

scoped instance scalar : Axes ℂ where
  idx := Unit
  fin := inferInstance
  vec := fun _ => 1
  coord := fun _ => LinearMap.id
  integral _ _ := Or.inr rfl
  total v := by simp

scoped instance prod : Axes (X × Y) where
  idx := idx X ⊕ idx Y
  fin := inferInstance
  vec := Sum.elim (fun i => (vec i,0)) (fun j => (0,vec j))
  coord := Sum.elim (fun i => (coord i).comp (LinearMap.fst _ _ _))
    (fun j => (coord j).comp (LinearMap.snd _ _ _))
  integral := by
    rintro (i|j) (k|l)
    · exact integral i k
    · exact Or.inl (map_zero (coord i))
    · exact Or.inl (map_zero (coord j))
    exact integral j l
  total := by
    rintro ⟨a,b⟩
    ext <;> simp [Fintype.sum_sum_type,Prod.fst_sum,Prod.snd_sum,total]

scoped instance pi (J : Type) [Finite J] : Axes (J → X) where
  idx := J × idx X
  fin := let := Fintype.ofFinite J; inferInstance
  vec := fun i => Pi.single i.1 (vec i.2)
  coord := fun i => (coord i.2).comp (LinearMap.proj i.1)
  integral := by
    rintro ⟨i,k⟩ ⟨j,l⟩
    by_cases h : i = j
    · subst i
      simpa using integral k l
    simp [Pi.single_eq_of_ne h]
  total := by
    let := Fintype.ofFinite J
    intro v
    funext j
    simp only [Fintype.sum_prod_type,Finset.sum_apply,Pi.smul_apply,
      LinearMap.comp_apply,LinearMap.proj_apply]
    rw [Fintype.sum_eq_single j (fun i hi => by simp [Pi.single_eq_of_ne hi.symm])]
    simpa using total (v j)


scoped instance hom : Axes (X →ₗ[ℂ] Y) where
  idx := idx X × idx Y
  fin := inferInstance
  vec := fun i => (coord i.1).smulRight (vec i.2)
  coord := fun i => (coord i.2).comp (LinearMap.applyₗ (vec i.1))
  integral := by
    rintro ⟨i,j⟩ ⟨k,l⟩
    change coord j (coord k (vec i) • vec l) = 0 ∨ _
    rcases integral k i with h|h
    · left
      rw [h,zero_smul,map_zero]
    change coord j (coord k (vec i) • vec l) = 0 ∨ coord j (coord k (vec i) • vec l) = 1
    rw [h,one_smul]
    exact integral j l
  total := by
    intro f
    apply LinearMap.ext
    intro v
    rw [Fintype.sum_prod_type,LinearMap.sum_apply]
    conv => rhs; rw [← total v,map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.sum_apply,map_smul,← total (f (vec i)),Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact smul_comm (coord j (f (vec i))) (coord i v) (vec j)

end Axes

end CatLib.Frobenius.Deformation
