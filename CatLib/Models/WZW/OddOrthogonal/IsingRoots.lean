/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:40:54 +08:00
-/
module

public import CatLib.Models.WZW.OddOrthogonal.Ising
public import CatLib.FusionCategory.Fermionic.WeakGeneration

/-! # Square roots of all Ising classes

The odd orthogonal construction gives infinitely many square roots
of one generator, separated even modulo pointed classes. Translation
then gives the same conclusion for the entire Ising subgroup, including
the class of any nonpointed model of dimension four (quantum-topology R1049).
-/

public section
namespace CatLib.Witt
open CategoryTheory WZW.TypeB

/-- Every element of the Ising subgroup has infinitely many square
roots even after passing to the quotient by pointed classes. -/
theorem infinite_roots_mod_pointed {a : WittGroup ℂ} (ha : a ∈ isingSubgroup ℂ) :
    Set.Infinite ((QuotientAddGroup.mk' (pointedSubgroup ℂ)) ''
      {x : WittGroup ℂ | 2 • x = a}) := by
  rw [Fermionic.isingSubgroup_eq] at ha
  obtain ⟨m,rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp ha
  have many := isingRelation.infinite_roots
  obtain ⟨_,⟨r,hr,rfl⟩⟩ := many.nonempty
  change 2 • r = classOf Ising.model at hr
  let q := QuotientAddGroup.mk' (pointedSubgroup ℂ)
  let d := m • r - r
  have inj : Function.Injective (fun x => x + q d) := fun _ _ h => add_right_cancel h
  refine (many.image inj.injOn).mono ?_
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  change 2 • x = classOf Ising.model at hx
  exact ⟨x + d, by
    change 2 • (x + d) = _
    rw [smul_add, hx, show 2 • d = _ from smul_sub (2 : ℕ) (m • r) r, smul_comm, hr, add_sub_cancel],
    map_add q x d⟩

/-- In particular the square roots of any Ising model are infinite. -/
theorem infinite_roots_of_ising {I : Model ℂ} (dim : fusionGlobalFPDim (C := I.C) ℂ = 4)
    (np : ¬ IsPointedTensorCategory (C := I.C)) :
    Set.Infinite {x : WittGroup ℂ | 2 • x = classOf I} := by
  have h := infinite_roots_mod_pointed (a := classOf I) (AddSubgroup.subset_closure ⟨I,dim,np,rfl⟩)
  exact fun fin => h (fin.image _)

end CatLib.Witt
