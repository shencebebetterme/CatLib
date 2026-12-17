/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:14:41 +08:00
-/
module

public import CatLib.Modular.WZW.AlcoveModule
public import CatLib.HopfAlgebra.Quantum.TensorCyclic

/-! # Lowest generators and cyclic tensor products of WZW modules

In any graded simple module a basis vector of minimal integral height is
a cyclic lowest vector. Pairing it with an alcove highest vector gives a
single generator in either tensor order.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory MonoidalCategory QuantumGroup QuantumGroup.Lusztig
open scoped TensorProduct Classical
set_option backward.isDefEq.respectTransparency false
variable {t : DynkinType} {k : ℕ}

namespace DynkinType
variable (Y : t.WeightModules k) [Simple Y]

theorem exists_lowest_index :
    ∃ j : Y.Index, ∀ i : Y.Index, t.height (Y.p.degree j) ≤ t.height (Y.p.degree i) := by
  have : Nontrivial Y.obj.V := by
    by_contra h
    let := not_nontrivial_iff_subsingleton.mp h
    apply id_nonzero Y
    exact WeightModule.hom_ext (FiniteModuleRep.hom_ext (ModuleCat.hom_ext
      (LinearMap.ext fun u => Subsingleton.elim _ _)))
  let := Y.p.basis.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 ℂ Y.obj.V)
  let := Y.p.basis.index_nonempty
  obtain ⟨j, _, hj⟩ := Finset.univ.exists_min_image
    (fun i => t.height (Y.p.degree i)) Finset.univ_nonempty
  exact ⟨j, fun i => hj i (Finset.mem_univ _)⟩

/-- Choose one homogeneous basis vector of minimal height. -/
def lowestIndex : Y.Index := (exists_lowest_index Y).choose

def lowestDegree := Y.p.degree (lowestIndex Y)

def lowestVector := Y.p.basis (lowestIndex Y)

theorem lowestDegree_le (i : Y.Index) :
    t.height (lowestDegree Y) ≤ t.height (Y.p.degree i) :=
  (exists_lowest_index Y).choose_spec i

theorem lowestVector_ne_zero : lowestVector Y ≠ 0 := Y.p.basis.ne_zero _

theorem lowestVector_proj : Y.p.proj (lowestDegree Y) (lowestVector Y) = lowestVector Y := by
  rw [lowestVector, WeightBasis.proj_basis, ite_eq_left (show Y.p.degree (lowestIndex Y) =
    lowestDegree Y from rfl)]

theorem lowestVector_weight :
    HasWeight (t.quantumDatum k) Y.obj (lowestDegree Y) (lowestVector Y) :=
  Y.p.toral _

theorem lowestVector_killed (i : Fin t.rank) (n : ℕ) (hn : 0 < n) :
    Y.obj.ρ (dp (t.quantumDatum k) .neg i n) (lowestVector Y) = 0 := by
  apply Y.p.basis.ext_elem
  intro j
  rw [map_zero, Finsupp.zero_apply]
  by_contra h
  have e := Y.p.shift .neg i n (lowestIndex Y) j h
  have l := lowestDegree_le Y j
  rw [e, map_add, lowestDegree] at l
  have := t.height_lower k i n hn
  omega

theorem lowestVector_cyclic (v : Y.obj.V) :
    ∃ r, Y.obj.ρ r (lowestVector Y) = v :=
  Y.cyclic (lowestVector_proj Y) (lowestVector_ne_zero Y) v

theorem proj_below_lowest (b : Fin t.rank → ℤ) (hb : t.height b < t.height (lowestDegree Y)) :
    Y.p.proj b = 0 := by
  apply Y.p.basis.ext
  intro j
  have h : Y.p.degree j ≠ b := fun e => (lowestDegree_le Y j).not_gt (e.symm ▸ hb)
  rw [WeightBasis.proj_basis, ite_eq_right h, LinearMap.zero_apply]

end DynkinType

namespace Weight
open DynkinType
variable (a : Weight t k) (Y : t.WeightModules k) [Simple Y]

theorem alcoveVector_cyclic (v : a.alcoveModule.obj.V) :
    ∃ r, a.alcoveModule.obj.ρ r a.alcoveVector = v :=
  a.simpleVector_cyclic a.realizable v

theorem highest_lowest_cyclic (v : (a.alcoveModule ⊗ Y).obj.V) :
    ∃ r, (a.alcoveModule ⊗ Y).obj.ρ r (a.alcoveVector ⊗ₜ[ℂ] lowestVector Y) = v :=
  WeightModule.tensor_cyclic_highest_lowest a.alcoveVector_highest.toBoundedHighest
    a.coord_factorial_ne_zero a.alcoveVector_cyclic (lowestVector_cyclic Y)
    (lowestVector_killed Y) v

theorem lowest_highest_cyclic (v : (Y ⊗ a.alcoveModule).obj.V) :
    ∃ r, (Y ⊗ a.alcoveModule).obj.ρ r (lowestVector Y ⊗ₜ[ℂ] a.alcoveVector) = v :=
  WeightModule.tensor_cyclic_lowest_highest a.alcoveVector_highest.toBoundedHighest
    a.coord_factorial_ne_zero a.alcoveVector_cyclic (lowestVector_cyclic Y)
    (lowestVector_weight Y) (lowestVector_killed Y) v

end Weight
end CatLib.WZW
