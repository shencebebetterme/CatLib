/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 17:52:39 +08:00
-/
module

public import Mathlib.RingTheory.FiniteType
public import Mathlib.Order.WellFounded
import Mathlib.RingTheory.PrincipalIdealDomain

/-! # Irreducible subfamilies of a finite type family

Every infinite set of points has an infinite subset on which the
algebra of coordinate functions is a domain. This formulation requires
neither a presentation of the points by equations nor a quotient space.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External

open Set Function
variable {k I : Type} [Field k]

private def restrictTo (k : Type) [Field k] (s : Set I) : (I → k) →ₐ[k] (s → k) :=
  AlgHom.pi (fun i => Pi.evalAlgHom k (fun _ => k) i.val)

/-- A maximal vanishing ideal among infinite subfamilies is prime. -/
theorem domain_subfamily [Infinite I] (A : Subalgebra k (I → k)) (hA : A.FG) :
    ∃ s : Set I, s.Infinite ∧ ∃ B : Subalgebra k (s → k),
      B.FG ∧ IsDomain B ∧ ∀ f ∈ A, (fun i : s => f i.val) ∈ B := by
  have := A.fg_iff_finiteType.mp hA
  have := Algebra.FiniteType.isNoetherianRing k A
  let van (s : Set I) : Ideal A := RingHom.ker ((restrictTo k s).comp A.val)
  let U := {s : Set I | s.Infinite}
  have hu : U.Nonempty := ⟨univ,infinite_univ⟩
  let s := argmaxOn van U hu
  have hs : s.Infinite := argmaxOn_mem van U hu
  have hvan (t : Set I) (f : A) : f ∈ van t ↔ ∀ i ∈ t, f.val i = 0 := by
    unfold van
    rw [RingHom.mem_ker]
    exact ⟨fun e i hi => congrFun e ⟨i,hi⟩,fun h => funext fun i => h i i.property⟩
  have full (f : A) (h : {i ∈ s | f.val i = 0}.Infinite) : ∀ i ∈ s, f.val i = 0 := by
    apply (hvan s f).mp
    let t := {i ∈ s | f.val i = 0}
    have hle : van s ≤ van t := fun g hg => (hvan t g).mpr fun i hi =>
      (hvan s g).mp hg i hi.1
    have eq : van s = van t := hle.eq_of_not_lt (not_argmaxOn_lt van U (a := t) h)
    rw [eq]
    exact (hvan t f).mpr fun i hi => hi.2
  let B := A.map (restrictTo k s)
  have := hs.to_subtype
  refine ⟨s,hs,B,hA.map _,?_,fun f hf => Subalgebra.mem_map.mpr ⟨f,hf,rfl⟩⟩
  refine (isDomain_iff_noZeroDivisors_and_nontrivial _).mpr ⟨⟨?_⟩,inferInstance⟩
  intro x y hxy
  obtain ⟨f,hf,ef⟩ := Subalgebra.mem_map.mp x.property
  obtain ⟨g,hg,eg⟩ := Subalgebra.mem_map.mp y.property
  have hs' : ({i ∈ s | f i = 0} ∪ {i ∈ s | g i = 0}).Infinite := by
    refine hs.mono fun i hi => ?_
    have e : x.val ⟨i,hi⟩ * y.val ⟨i,hi⟩ = 0 := congrArg (fun a : B => a.val ⟨i,hi⟩) hxy
    rw [← ef,← eg] at e
    exact (mul_eq_zero.mp e).imp (fun h => ⟨hi,h⟩) (fun h => ⟨hi,h⟩)
  rcases infinite_union.mp hs' with h | h
  · left
    apply Subtype.ext
    rw [← ef]
    exact funext fun i => full ⟨f,hf⟩ h i.val i.property
  right
  apply Subtype.ext
  rw [← eg]
  exact funext fun i => full ⟨g,hg⟩ h i.val i.property

end CatLib.Frobenius.External
