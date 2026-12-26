/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 02:29:39 +08:00
-/
module
public import CatLib.HopfAlgebra.FiniteModuleRep.FiniteRigid

public import CatLib.FusionCategory.Composition.Factors
public import CatLib.HopfAlgebra.Functions.Simple
public import CatLib.HopfAlgebra.FiniteModuleRep.RightKernel.NeutralQuotient
public import CatLib.HopfAlgebra.FiniteModuleRep.PointedDimension

/-! # Central composition series of nilpotent semisimple Hopf algebras -/

@[expose] public section
noncomputable section
namespace CatLib.FusionSeries
open CategoryTheory MonoidalCategory FiniteModuleRep Module
open scoped Classical FiniteFunctions
-- Use the function coalgebra dual to multiplication on G.
local instance functionCoalgebra (k G : Type*) [Field k] [Group G] [Finite G] :
    CoalgebraStruct k (G → k) := (inferInstance : Bialgebra k (G → k)).toCoalgebraStruct
open FusionCenter FusionGrading GradingCenter
attribute [local instance] neutralFusionCategory centerRigid FusionCategory.center
  ClosedSimpleClasses.fusionCategory semisimpleFusion
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
universe u

/-- A central series with factors k^G for simple G, labelled by the
underlying groups. Nonterminal inclusions are proper and central, and
the kernel of the Hopf projection is exactly H(k^G)⁺. The one-dimensional
algebra has the empty list of factors. -/
inductive FunctionSeries (k : Type u) [Field k] :
    ∀ (H : Type u) [Ring H] [HopfAlgebra k H], List Factor.{u} → Prop where
  | trivial {H : Type u} [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]
      (h : finrank k H = 1) : FunctionSeries k H []
  | simple {H G : Type u} [Ring H] [HopfAlgebra k H] [Group G] [Fintype G] [IsSimpleGroup G]
      (j : (G → k) →ₐc[k] H) (hj : Function.Bijective j) : FunctionSeries k H [factor G]
  | step {H G B : Type u} [Ring H] [HopfAlgebra k H] [Ring B] [HopfAlgebra k B]
      [FiniteDimensional k B] [Group G] [Fintype G] [IsSimpleGroup G] {s}
      (j : (G → k) →ₐc[k] H) (hj : Function.Injective j) (proper : ¬ Function.Surjective j)
      (central : ∀ f a, Commute (j f) a)
      (p : H →ₐc[k] B) (hp : Function.Surjective p) (large : 1 < finrank k B)
      (ker : ∀ a, p a = 0 ↔ ∃ (u : H) (f : G → k), f 1 = 0 ∧ a = u * j f)
      (tail : FunctionSeries k B s) : FunctionSeries k H (factor G :: s)

variable {k H G : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [Ring H] [HopfAlgebra k H] [FiniteDimensional k H] [IsSemisimpleRing H]
  [Group G] [Fintype G]

attribute [local instance] CatLib.FiniteModuleRep.finiteRigid

local notation "R" => FiniteModuleRep k H
section
variable [Fintype (SimpleClass (FiniteModuleRep k H))]
  (d : FusionGrading k (FiniteModuleRep k H) G)
local notation "B" => Neutral d

omit [CharZero k] in
theorem order_quotient (hf : d.IsFaithful) :
    finrank k H = Fintype.card G * finrank k (B) := by
  obtain ⟨e,_,_,_⟩ := fiber_equivalence d
  let : e.functor.Additive := Functor.additive_of_preserves_binary_products _
  have h := fusionGlobalFPDim_equivalence k e
  change fusionGlobalFPDim (C := d.Component 1) k =
    fusionGlobalFPDim (C := FiniteModuleRep k (B)) k at h
  rw [d.globalFPDim_neutral_eq,fusionGlobalFPDim_eq_finrank] at h
  have a := d.faithful_iff_fpDim.mp hf
  rw [fusionGlobalFPDim_eq_finrank,h] at a
  exact_mod_cast a

omit [CharZero k] [Fintype G] in
theorem nilpotent_quotient (h : IsNilpotentFusion (R)) :
    IsNilpotentFusion (FiniteModuleRep k (B)) := by
  obtain ⟨e,_,_,_⟩ := fiber_equivalence d
  exact (d.neutralClasses.nilpotent_subcategory h).of_equivalence (k := k) e

omit [CharZero k] [Fintype G] in
theorem quotient_centers : HaveEquivalentCenters k (d.Component 1) (FiniteModuleRep k (B)) := by
  obtain ⟨e,_,_,_⟩ := fiber_equivalence d
  exact HaveEquivalentCenters.ofTensorEquivalence e

end

/-- Choose the Hopf series and the categorical series simultaneously.
The two lists agree in order for this choice of composition series. -/
theorem hopf_series (nil : IsNilpotentFusion (FiniteModuleRep k H)) :
    ∃ s, FunctionSeries k H s ∧ Composition k (FiniteModuleRep k H) s := by
  induction hn : finrank k H using Nat.strong_induction_on generalizing H with
  | h n ih =>
    let := SimpleClass.fintype k (FiniteModuleRep k H)
    rcases PerfectFusion.grading_or_trivial k nil with one | ⟨L,l,t,u,γ,f⟩
    · have dim : finrank k H = 1 := by
        rw [fusionGlobalFPDim_eq_finrank] at one
        exact_mod_cast one
      exact ⟨[],.trivial dim,.vec (by rw [globalFPDim_center,one,one_pow])⟩
    obtain ⟨G,g,w,s,d,hf⟩ := simple_grading γ f
    let j := inclusion d
    have inj : Function.Injective j := GradingCenter.injective d hf
    have eq := order_quotient d hf
    by_cases sur : Function.Surjective j
    · have e := (LinearEquiv.ofBijective j.toAlgHom.toLinearMap ⟨inj,sur⟩).finrank_eq
      rw [Module.finrank_pi] at e
      have dim : fusionGlobalFPDim (C := d.Component 1) k = 1 := by
        rw [d.globalFPDim_neutral_eq]
        apply mul_left_cancel₀ (show (Fintype.card G : ℝ) ≠ 0 by positivity)
        rw [← d.faithful_iff_fpDim.mp hf,mul_one,fusionGlobalFPDim_eq_finrank,e]
      exact ⟨_,.simple j ⟨inj,sur⟩,.cons (extension d hf)
        (.vec (by rw [globalFPDim_center,dim,one_pow]))⟩
    · have nt : Nontrivial (Neutral d) := Function.Injective.nontrivial
          (Function.LeftInverse.injective
            (show Function.LeftInverse (Bialgebra.counitAlgHom k (Neutral d))
              (algebraMap k (Neutral d)) from fun a => Bialgebra.counit_algebraMap (A := Neutral d) a))
      have big : 1 < finrank k (Neutral d) := by
        by_contra! le
        have one := le_antisymm le (show 1 ≤ finrank k (Neutral d) from Module.finrank_pos)
        apply sur
        apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (f := j.toAlgHom.toLinearMap) ?_).mp inj
        rw [Module.finrank_pi,eq,one,mul_one]
      have lt : finrank k (Neutral d) < n := by
        rw [← hn,eq]
        exact lt_mul_of_one_lt_left Module.finrank_pos Fintype.one_lt_card
      obtain ⟨a,p,q⟩ := ih _ lt (H := Neutral d) (nilpotent_quotient d nil) rfl
      exact ⟨_,.step j inj sur (GradingCenter.central d) (project d)
        (project_surjective d) big (project_kernel d) p,
        .cons (extension d hf) (q.transfer (quotient_centers d).symm)⟩

/-- Natale, Corollary 5.2 in the nilpotent setting of §5.2.
Any specified categorical factor list agrees up to permutation with
the simple groups dual to the factors in a central Hopf series. -/
theorem Composition.hopf {s : List Factor.{u}} (p : Composition k (FiniteModuleRep k H) s)
    (nil : IsNilpotentFusion (FiniteModuleRep k H)) :
    ∃ t, FunctionSeries k H t ∧ List.Perm s t := by
  obtain ⟨t,q,r⟩ := hopf_series nil
  exact ⟨t,q,p.unique r⟩

omit [IsAlgClosed k] [CharZero k] [IsSemisimpleRing H] [FiniteDimensional k H] in
theorem FunctionSeries.empty (h : FunctionSeries k H []) : finrank k H = 1 := by
  cases h with
  | trivial e => exact e

/-- With a nontrivial Hopf algebra no empty-factor convention is needed. -/
theorem Composition.hopf_nontrivial {s : List Factor.{u}}
    (p : Composition k (FiniteModuleRep k H) s)
    (nil : IsNilpotentFusion (FiniteModuleRep k H)) (big : 1 < finrank k H) :
    ∃ b t, FunctionSeries k H (b :: t) ∧ List.Perm s (b :: t) := by
  obtain ⟨_|⟨b,t⟩,h,r⟩ := p.hopf nil
  · exact (big.ne' h.empty).elim
  exact ⟨b,t,h,r⟩

end CatLib.FusionSeries
