/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:43:11 +08:00
-/
module

public import CatLib.FusionCategory.Grading.ImageConstituents
public import CatLib.FusionCategory.Grading.MoritaExtension
public import CatLib.FusionCategory.Pointed.GroupQuotient

/-! # Nilpotent towers and Morita partners

A tensor equivalence carries a nilpotent tower to a nilpotent tower.
In a graded category, one adjoint step reaches the neutral component.
Using the Morita extension theorem therefore proves closure under graded
extensions. Resizing the Morita partner handles varying universes.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory Limits
open scoped Classical CatLib.SerreSubcategory
attribute [local instance] FusionCenter.centerRigid
attribute [local instance] Abelian.hasFiniteBiproducts FusionGrading.neutralFusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

universe u v w
variable {k : Type w} [Field k] [IsAlgClosed k]
    {C : Type u} [Category.{v} C] [FusionCategory k C]
    {P : Type*} [Category* P] [FusionCategory k P]

omit [IsAlgClosed k] in
/-- An upper bound on the iterated adjoint starting at the whole category
is enough for nilpotence. -/
theorem nilpotent_of_adjoint_le {n : ℕ}
    (h : adjointSubcategory^[n] (⊤ : ObjectProperty C) ≤ IsSumOfTensorUnits) :
    IsNilpotentFusion C := by
  have e (m : ℕ) : adjointSubcategory^[m] (⊤ : ObjectProperty C) = tensorUpperCentral m := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, tensorUpperCentral]
  rw [e] at h
  exact ⟨n,fun X => ⟨h X,units_le_upperCentral n X⟩⟩

/-- A linear tensor equivalence preserves nilpotence. -/
theorem IsNilpotentFusion.of_equivalence (nil : IsNilpotentFusion P) (e : P ≌ C)
    [e.functor.Monoidal] [e.functor.Linear k] : IsNilpotentFusion C := by
  let : e.functor.Additive := Functor.additive_of_preserves_binary_products _
  obtain ⟨n,h⟩ := (TensorConstituents.ofFunctor k e.functor).adjoint_tower nil
  rw [TensorConstituents.image_top_equivalence] at h
  exact nilpotent_of_adjoint_le h

section Grading
variable [Fintype (SimpleClass C)] {G : Type*} [Group G] (γ : FusionGrading k C G)
    (e : P ≌ γ.Component 1) [e.functor.Monoidal] [e.functor.Linear k]

/-- The inclusion of the neutral component, with its source given by e. -/
abbrev FusionGrading.neutralInclusion := e.functor ⋙ (γ.component k C 1).ι

/-- The image support of a presentation of the neutral category is the
neutral component itself. -/
theorem FusionGrading.image_neutralInclusion [e.functor.Additive] :
    (TensorConstituents.ofFunctor k (γ.neutralInclusion e)).image ⊤ = γ.component k C 1 := by
  rw [TensorConstituents.image_top_eq]
  funext X
  apply propext
  constructor
  · rintro ⟨Y,⟨s⟩⟩
    exact (γ.component k C 1).prop_of_iso s (e.functor.obj Y).property
  · intro hx
    let Y : γ.Component 1 := ⟨X,hx⟩
    exact ⟨e.inverse.obj Y,⟨(γ.component k C 1).ι.mapIso (e.counitIso.app Y)⟩⟩

include e in
/-- A group extension of a nilpotent category is nilpotent.
The grading need not be faithful for this assertion. -/
theorem FusionGrading.nilpotent_of_neutral (nil : IsNilpotentFusion P) : IsNilpotentFusion C := by
  let : e.functor.Additive := Functor.additive_of_preserves_binary_products _
  obtain ⟨n,h⟩ := (TensorConstituents.ofFunctor k (γ.neutralInclusion e)).adjoint_tower nil
  rw [γ.image_neutralInclusion e] at h
  apply nilpotent_of_adjoint_le (n := n+1)
  rw [Function.iterate_succ_apply]
  exact ((adjointSubcategory_mono.iterate n) (γ.adjoint_le_neutral k C)).trans h

end Grading

variable [CharZero k]

/-- Realize a Morita partner with the same object and morphism universes
as the given category. The resulting model is tensor equivalent to the
original partner, not merely Morita equivalent to it. -/
theorem HaveEquivalentCenters.exists_sizedPartner (h : HaveEquivalentCenters k C P) :
    ∃ M : FusionModel.{u,v,w} k, ∃ e : P ≌ M.carrier,
      e.functor.Linear k ∧ Nonempty e.functor.Monoidal ∧ HaveEquivalentCenters k C M.carrier := by
  let := FusionCategory.center k C
  obtain ⟨A,lag,e,lin,⟨mon⟩⟩ := h.symm.exists_lagrangian_tensorEquivalence
  let := RightModules.negativeFusion k A.X lag.1
  let : MonoidalCategory (RightModules A.X) := RightModules.negativeMonoidal A.X
  let : e.functor.Monoidal := mon
  obtain ⟨M,t,lt,⟨mt⟩⟩ := FusionCategory.exists_equivalentModel.{v,w,u} k (RightModules A.X)
  let : t.functor.Monoidal := mt
  let : t.inverse.Monoidal := t.inverseMonoidal
  let f := e.trans t.symm
  let : f.functor.Monoidal := inferInstanceAs (e.functor ⋙ t.inverse).Monoidal
  let : f.functor.Linear k := inferInstanceAs ((e.functor ⋙ t.inverse).Linear k)
  exact ⟨M,f,inferInstance,⟨inferInstance⟩,h.trans (HaveEquivalentCenters.ofTensorEquivalence f)⟩

/-- An arbitrary nilpotent partner suffices for weak group-theoreticalness. -/
theorem weaklyGroupTheoretical_of_nilpotentPartner (nil : IsNilpotentFusion P)
    (h : HaveEquivalentCenters k C P) : IsWeaklyGroupTheoreticalFusion k C := by
  obtain ⟨M,e,_,⟨_⟩,centers⟩ := h.exists_sizedPartner
  exact ⟨M,nil.of_equivalence (k := k) e,centers⟩

/-- EGNO 9.8.4, closure under faithful graded extensions. -/
theorem FusionGrading.weaklyGroupTheoretical [Fintype (SimpleClass C)]
    {G : Type*} [Group G] (γ : FusionGrading k C G) (faithful : γ.IsFaithful)
    (neutral : IsWeaklyGroupTheoreticalFusion k (γ.Component 1)) :
    IsWeaklyGroupTheoreticalFusion k C := by
  obtain ⟨P,nil,z⟩ := neutral
  obtain ⟨B,h,δ,_,e,⟨_⟩,_⟩ := γ.exists_morita_extension faithful
    (categoricallyMoritaEquivalent_iff_equivalentCenters.mpr z)
  let := SimpleClass.fintype k B.carrier
  exact weaklyGroupTheoretical_of_nilpotentPartner (δ.nilpotent_of_neutral e nil) h.equivalentCenters

end CatLib
