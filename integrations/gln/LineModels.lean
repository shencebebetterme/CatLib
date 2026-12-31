/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 12:43:42 +08:00
-/
import integrations.gln.IntegralOrders
import CatLib.FusionCategory.Frobenius.CurveModels

/-! # Descent of geometric line tests to finite fields of constants -/

noncomputable section
namespace CatLib.Frobenius.Gln.TameLine
open PadicSections PadicSections.B PadicSections.V PadicSections.G
open External.Companion.Specialization External.Companion.Specialization.Axis
open HE FunctionFieldLFunctionRoots₂ Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

open Polynomial

variable {k l : Type} [Field k] [Field l]

theorem finite_constants (y : RatFunc k) :
    ∃ S : Set k, S.Finite ∧ ∀ U : Subfield (RatFunc k), RatFunc.X ∈ U →
      (∀ a ∈ S, RatFunc.C a ∈ U) → y ∈ U := by
  have poly (P : Polynomial k) : ∃ S : Set k, S.Finite ∧
      ∀ U : Subfield (RatFunc k), RatFunc.X ∈ U →
      (∀ a ∈ S, RatFunc.C a ∈ U) → algebraMap k[X] (RatFunc k) P ∈ U := by
    induction P using Polynomial.induction_on' with
    | add _ _ u v =>
      obtain ⟨S,s,h⟩ := u
      obtain ⟨T,t,w⟩ := v
      refine ⟨S ∪ T,s.union t,fun U m c => ?_⟩
      rw [map_add]
      exact U.add_mem (h U m fun a ha => c a (.inl ha)) (w U m fun a ha => c a (.inr ha))
    | monomial i a =>
      refine ⟨{a},finite_singleton _,fun U m c => ?_⟩
      rw [← C_mul_X_pow_eq_monomial,map_mul,map_pow,RatFunc.algebraMap_C,RatFunc.algebraMap_X]
      exact mul_mem (c _ rfl) (pow_mem m _)
  induction y using RatFunc.induction_on with
  | f P Q _ =>
    obtain ⟨S,s,h⟩ := poly P
    obtain ⟨T,t,w⟩ := poly Q
    exact ⟨S ∪ T,s.union t,fun U m c => U.div_mem
      (h U m fun a ha => c a (.inl ha)) (w U m fun a ha => c a (.inr ha))⟩

theorem models (l : Type) [Field l] [Finite l] [Algebra l k] [Algebra.IsAlgebraic l k] :
    Models (RatFunc k) (AlgebraicClosure (RatFunc k)) := by
  intro H fin sub
  let A := algebraMap (RatFunc k) (AlgebraicClosure (RatFunc k))
  have u : (A ⁻¹' H).Finite := fin.preimage A.injective.injOn
  choose S s m using finite_constants (k := k)
  let T := ⋃ a ∈ A ⁻¹' H, S a
  have f : T.Finite := u.biUnion fun a _ => s a
  let L := IntermediateField.adjoin l T
  have := f.to_subtype
  have : FiniteDimensional l L := IntermediateField.finiteDimensional_adjoin
    (fun x _ => Algebra.IsIntegral.isIntegral x)
  have : Finite L := Module.finite_of_finite l
  have : Algebra.IsAlgebraic L k := Algebra.IsAlgebraic.tower_top (K := l) _
  obtain ⟨_,_,h,d⟩ := closure_tower L k
  let Ω := Cl (RatFunc L)
  have : Algebra.IsAlgebraic (RatFunc k) Ω :=
    Algebra.IsAlgebraic.tower_top (K := RatFunc L) _
  have : IsAlgClosure (RatFunc k) Ω := ⟨inferInstance,inferInstance⟩
  let e := IsAlgClosure.equiv (RatFunc k) (AlgebraicClosure (RatFunc k)) Ω
  let i := algebraMap (RatFunc k) Ω
  let j := algebraMap (RatFunc L) Ω
  let U := j.fieldRange.comap i
  have var : RatFunc.X ∈ U := ⟨RatFunc.X,h.fix.symm⟩
  have base (a) (ha : a ∈ T) : RatFunc.C a ∈ U := by
    let b : L := ⟨a,IntermediateField.subset_adjoin _ _ ha⟩
    exact ⟨RatFunc.C b,(h.base b).symm⟩
  refine ⟨RatFunc L,inferInstance,⟨L,inferInstance,inferInstance,inferInstance,
    ratFunc_isFunField L⟩,e.toRingEquiv,?_,?_⟩
  · rintro _ ⟨b,hb,rfl⟩
    obtain ⟨a,rfl⟩ := sub hb
    have p := m a U var (fun c hc => base c (mem_biUnion hb hc))
    change e (A a) ∈ range j
    rw [show e (A a) = i a from e.commutes a]
    exact p
  rintro _ ⟨a,rfl⟩
  refine ⟨algebraMap (RatFunc L) (RatFunc k) a,?_⟩
  exact (e.commutes _).trans (IsScalarTower.algebraMap_apply (RatFunc L) (RatFunc k) Ω a).symm

theorem geometric_line (l : Type) [Field l] [Finite l] (k : Type) [Field k]
    [Algebra l k] [Algebra.IsAlgebraic l k] [IsAlgClosed k]
    (p : ℕ) [Fact p.Prime] [CharP k p] :
    ∃ V : ValuationSubring (AlgebraicClosure (RatFunc k)),
      Axis.Line k (RatFunc k) V (coord k (AlgebraicClosure (RatFunc k))) := by
  let E := AlgebraicClosure (RatFunc k)
  let f := algebraMap (RatFunc k) E
  obtain ⟨V,v⟩ := exists_valuationSubring_comap_algebraMap_eq₃ (Ω := E) (line (some (0:k))).val
  have tr : Transcendental k (coord k E) :=
    (transcendental_algebraMap_iff f.injective).mpr RatFunc.transcendental_X
  refine ⟨V,tr,⟨tr.ne_zero,?_⟩,fun c => ?_,⟨RatFunc.X,rfl⟩,fun c =>
    ⟨RatFunc.C c,(IsScalarTower.algebraMap_apply k (RatFunc k) E c).symm⟩,
    geometric_orders (p := p) v,models l⟩
  · rw [coord,← valuation_comap_algebraMap_lt_one_iff₂,v]
    simpa using (finite_unif (0:k)).1
  rw [IsScalarTower.algebraMap_apply k (RatFunc k) E]
  change algebraMap k (RatFunc k) c ∈ V.comap f
  rw [show V.comap f = _ from v]
  exact (line (some (0:k))).property.1 c

open Lean in
run_cmd do
  for name in [``geometric_orders, ``models, ``geometric_line,
      ``Axis.Line.inertia] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln.TameLine
