/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:38:25 +08:00
-/
module

public import CatLib.FusionCategory.Witt.PropertySPowers
public import CatLib.FusionCategory.Witt.WeakRepresentatives
public import CatLib.FusionCategory.Grading.SubcategoryLabels

/-! # Property S and weak group-theoreticality

A nonempty product with no opposite pair is anisotropic. It contains a
non-nilpotent full tensor factor, so its Witt class cannot have a weakly
group-theoretical representative.
-/

@[expose] public section
noncomputable section
namespace CatLib.Witt
open CategoryTheory MonoidalCategory ClosedSimpleClasses
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {X Y : Model k} {L : List (Model k)}

namespace Model.PropertyS

omit [CharZero k] in
theorem adjoint_top (s : X.PropertyS) :
    adjointSubcategory (⊤ : ObjectProperty X.C) = ⊤ := by
  obtain ⟨V,t,ne⟩ := s.exists_nonunit
  have h : IsTensorSubcategory (adjointSubcategory (⊤ : ObjectProperty X.C)) :=
    tensorSerreClosure_isTensor _
  have e := s.top_of_adjoint (h.simpleClasses (k:=k)) ne (by
    rw [h.simpleClasses_property]
    exact fun _ _ _ incl => incl _ ⟨V,trivial,t,⟨Iso.refl _⟩⟩)
  rw [← h.simpleClasses_property (k:=k),e,property_top]

omit [CharZero k] in
theorem not_nilpotent (s : X.PropertyS) : ¬ IsNilpotentFusion X.C := by
  rintro ⟨n,h⟩
  have t : tensorUpperCentral (C:=X.C) n = ⊤ := by
    clear h
    induction n with
    | zero => rfl
    | succ n ih => rw [tensorUpperCentral,ih,s.adjoint_top]
  apply s.nonpointed
  intro V v
  apply (tensor_dual_trivial_iff_invertible (k:=k) V).mp
  exact (h _).mp (by rw [t];trivial)

end Model.PropertyS

omit [CharZero k] in
theorem Product.nilpotent_right {Z : Model k} (p : Product X Y Z)
    (n : IsNilpotentFusion Z.C) : IsNilpotentFusion Y.C :=
  n.of_embedding k p.G p.gg

namespace PropertySProduct

theorem reduced_not_mem (l : Letters L) (r : Reduced L) (ne : L ≠ []) :
    classOf (Model.tensorList L) ∉ pointedSubgroup k ⊔ isingSubgroup k := by
  intro h
  have n := (anisotropic_nilpotent_iff (X:=Model.tensorList L) (anisotropic l r)).mpr h
  cases L with
  | nil => exact ne rfl
  | cons X L =>
    exact (l X List.mem_cons_self).not_nilpotent
      (((Model.tensorList L).tensorProduct X).nilpotent_right n)

/-- A product of property S factors belongs to the pointed and Ising
subgroup exactly when every factor can be cancelled. -/
theorem mem_iff_zero (l : Letters L) :
    classOf (Model.tensorList L) ∈ pointedSubgroup k ⊔ isingSubgroup k ↔
      classOf (Model.tensorList L) = 0 := by
  obtain ⟨T,t,r,_,e⟩ := reduced_form l
  rw [e]
  refine ⟨fun h => ?_,fun h => h.symm ▸ AddSubgroup.zero_mem _⟩
  by_cases ne : T = []
  · simp [ne]
  exact (reduced_not_mem t r ne h).elim

theorem not_weak (l : Letters L) (r : Reduced L) (ne : L ≠ [])
    (e : classOf Y = classOf (Model.tensorList L)) :
    ¬ IsWeaklyGroupTheoreticalFusion k Y.C := by
  intro h
  exact reduced_not_mem l r ne (e ▸ weak_mem_pointed_ising_over (X:=Y) h)

end PropertySProduct
end CatLib.Witt
