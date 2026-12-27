/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 13:52:56 +08:00
-/
module

public import CatLib.FusionCategory.Braid.Split
public import CatLib.FusionCategory.Braid.WeaklyGroupTheoretical
public import CatLib.FusionCategory.Grading.GaloisPointed
public import CatLib.FusionCategory.Grading.TransparentStabilizer
public import CatLib.FusionCategory.Witt.IntegralBraided

/-! # Degree-two neutral components

A transparent common stabilizer splits the noninvertible simples on
de-equivariantization. Thus a braided fusion category with simple dimensions
one and two is group-theoretical. A faithful graded extension of such a
category is weakly group-theoretical.

Motivated by the metaplectic braid image problem, quantum-topology
4934c65, R1096, copyright 2026 Anthropic PBC, Apache-2.0.
-/

@[expose] public section
noncomputable section
namespace CatLib.DegreeTwo
open CategoryTheory MonoidalCategory Limits ClosedSimpleClasses
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 1600000

variable {C : Type*} [Category* C] [BraidedFusionCategory ℂ C]

/-- A nontrivial algebra supported on the stabilizer forces the induced
module to split, by the free-forgetful adjunction. -/
theorem not_simple_free [Fintype (SimpleClass C)] {A : C} [MonObj A]
    (et : IsConnectedEtaleAlgebraObject ℂ A) (big : 1 < fusionFPDim ℂ A)
    (i : SimpleClass C) (st : (leftStabilizer ℂ i.rep).property A) :
    ¬ Simple ((rightModuleMonad A).free.obj i.rep) := by
  let := et.1.1
  let := RightModules.rigid ℂ A et.1.2
  let := RightModules.fusion ℂ A et
  let M := (rightModuleMonad A).free.obj i.rep
  intro h
  have rank : Module.finrank ℂ (i.rep ⟶ i.rep ⊗ A) = 1 :=
    (LinearAdjunction.homEquiv ℂ (RightModules.freeAdjunction A) i.rep M).finrank_eq.trans
      (finrank_endomorphism_simple_eq_one ℂ M)
  have upper : fusionFPDim ℂ (i.rep ⊗ A) = fusionFPDim ℂ i.rep := by
    rw [fusionFPDim_sum_simples,Finset.sum_eq_single i]
    · rw [rank,Nat.cast_one,one_mul]
    · intro j _ ne
      have z : Module.finrank ℂ (j.rep ⟶ i.rep ⊗ A) = 0 := by
        by_contra p
        exact ne (tensor_stabilizer_isotypic i st j
          (Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero p)))
      rw [z,Nat.cast_zero,zero_mul]
    · simp
  rw [fusionFPDim_tensor] at upper
  exact (lt_mul_of_one_lt_right (fusionFPDim_rep_pos ℂ i) big).ne upper.symm

variable {D : Type*} [Category.{0} D] [BraidedFusionCategory ℂ D]

/-- In the nonnilpotent case the common stabilizer gives a transparent
regular algebra whose module category is pointed. -/
theorem Small.pointed_deequivariantization (s : Small ℂ D) (nil : ¬ IsNilpotentFusion D) :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (F : FDRep ℂ G ⥤ D)
      (_ : F.Braided) (_ : F.Additive) (_ : F.Linear ℂ) (_ : F.Full) (_ : F.Faithful),
      (∀ X : D, Centralizes X (Deequivariantization.algebra F).X) ∧
      (letI := RightModules.fusion ℂ (Deequivariantization.algebra F).X
        (Deequivariantization.functionAlgebra_connectedEtale F)
       IsPointedTensorCategory (C := Deequivariantization.Modules F)) := by
  let := SimpleClass.fintype ℂ D
  obtain ⟨g,hg,ng,_,_,tr,fix⟩ := common_boson s nil
  let S := ClosedSimpleClasses.generated ℂ ({g} : Set (SimpleClass D))
  have le (Q : ClosedSimpleClasses ℂ D) (h : Q.mem g) : S ≤ Q := by
    intro j hj
    exact (Q.simple_rep j).mp (Q.isTensor.of_generated ℂ
      (S := {g}) (by rintro _ rfl; exact (Q.simple_rep _).mpr h) hj)
  have central : S ≤ (⊤ : ClosedSimpleClasses ℂ D).centralizer :=
    le _ (by rw [← simple_rep,centralizer,centralizerClasses_property,property_top]; exact tr)
  have stab (i : SimpleClass D) (hi : ¬ IsTensorInvertible i.rep) : S ≤ leftStabilizer ℂ i.rep :=
    le _ ⟨hg,fix _ hi⟩
  have big : 1 < S.fpDim := by
    have h : trivial ℂ < S := by
      apply lt_of_le_of_ne (trivial_le _)
      intro eq
      have m : S.mem g := .of_mem rfl
      rw [← eq] at m
      exact ng m
    simpa only [fpDim_trivial] using strictMono_fpDim h
  obtain ⟨i,hi⟩ : ∃ i : SimpleClass D, ¬ IsTensorInvertible i.rep := by
    by_contra! pt
    exact nil (nilpotent_of_pointed ℂ fun X _ => (pt (SimpleClass.of X)).of_iso (SimpleClass.repOfIso X))
  let := S.symmetryOfTransparent central
  have t := (S.positive_of_stabilizer central i (stab i hi)).isTannakian
  obtain ⟨G,group,finite,F,br,add,lin,full,faith,supp,size⟩ := S.exists_regular_embedding central t
  let A := (Deequivariantization.algebra F).X
  have et := Deequivariantization.functionAlgebra_connectedEtale F
  refine ⟨G,group,finite,F,br,add,lin,full,faith,?_,?_⟩
  · intro X
    have c := (property_le_iff ..).mpr central _ supp
    rw [centralizer,centralizerClasses_property,property_top] at c
    exact (c X True.intro).symm
  let := et.1.1
  let := RightModules.rigid ℂ A et.1.2
  let := RightModules.fusion ℂ A et
  apply pointed_target s (rightModuleMonad A).free
  · intro M
    obtain ⟨r⟩ := RightModules.nonempty_freeRetract et.1.2 M
    exact ⟨M.A,M,r.i,𝟙 _,inferInstance,inferInstance⟩
  intro j hj
  exact not_simple_free et (size.symm ▸ big) j ((property_le_iff ..).mpr (stab j hj) A supp)

/-- Strengthening the degree-two braid criterion to a Morita statement. -/
theorem Small.groupTheoretical (s : Small ℂ D) : IsGroupTheoreticalFusion ℂ D := by
  by_cases nil : IsNilpotentFusion D
  · exact groupTheoretical_of_integral_nilpotent_braided s.integral nil
  obtain ⟨G,g,f,F,br,add,lin,full,faith,_,pt⟩ := s.pointed_deequivariantization nil
  exact Deequivariantization.groupTheoretical_of_pointed_modules F pt

attribute [local instance] FusionGrading.neutralFusionCategory

/-- For an arbitrary faithful grading, the degree-two bound need only hold
on the neutral simples. The other dimensions can be irrational. -/
theorem weak_of_small_neutral [Fintype (SimpleClass D)] {G : Type*} [Group G]
    (γ : FusionGrading ℂ D G) (faith : γ.IsFaithful)
    (bound : ∀ i : SimpleClass D, γ.degree i = 1 →
      fusionFPDim ℂ i.rep = 1 ∨ fusionFPDim ℂ i.rep = 2) :
    IsWeaklyGroupTheoreticalFusion ℂ D := by
  apply γ.weaklyGroupTheoretical faith
  apply weaklyGroupTheoretical_of_groupTheoretical ℂ
  let := BraidedFusionCategory.ofExisting ℂ (γ.Component 1)
  apply Small.groupTheoretical
  intro i
  let j := γ.neutralClasses.simpleEquiv i
  rw [γ.neutralClasses.fpDim_obj i.rep,← fusionFPDim_iso ℂ (γ.neutralClasses.underlyingRepIso i)]
  exact bound j.val j.property

end CatLib.DegreeTwo
