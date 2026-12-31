/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 03:36:56 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.OrbitRanks

/-! # Specialization of span membership for families of operators
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth.Torus
open Module Filter Topology Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 670000

variable {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
variable {X Y Z I : Type} [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y] [AddCommGroup Z] [Module ℂ Z]


theorem Varies.prod {u : Point κ → X} {v : Point κ → Y} (a : Varies u) (b : Varies v) :
    Varies (fun φ => (u φ, v φ)) := by
  have e (φ) : (u φ,v φ) = LinearMap.inl ℂ X Y (u φ) + LinearMap.inr ℂ X Y (v φ) := by
    simp
  rw [show (fun φ => (u φ,v φ)) = _ from funext e]
  exact (a.map _).add (b.map _)

theorem Varies.pi [Fintype I] {u : Point κ → I → X}
    (h : ∀ i, Varies (fun φ => u φ i)) : Varies u := by
  let f (i : I) : X →ₗ[ℂ] (I → X) := LinearMap.single (R := ℂ) (φ := fun _ : I => X) i
  have e : u = fun φ => ∑ i, f i (u φ i) :=
    funext fun φ => (LinearMap.sum_single_apply (fun _ : I => X) (u φ)).symm
  rw [e]
  exact Varies.sum _ fun i _ => (h i).map (f i)

theorem Varies.hom [FiniteDimensional ℂ X] {f : Point κ → X →ₗ[ℂ] Y}
    (h : ∀ x, Varies (fun φ => f φ x)) : Varies f := by
  let b := finBasis ℂ X
  have e : f = fun φ => ∑ i, LinearMap.smulRightₗ (b.coord i) (f φ (b i)) := by
    refine funext fun φ => LinearMap.ext fun x => ?_
    rw [LinearMap.sum_apply]
    simpa only [map_sum,map_smul,LinearMap.smulRightₗ_apply,LinearMap.smulRight_apply,
      Basis.coord_apply] using congrArg (f φ) (b.sum_repr x).symm
  rw [e]
  exact Varies.sum _ fun i _ => (h (b i)).map _

def appendVector (u : I → X) (x : X) : Option I → X
  | none => x
  | some i => u i

theorem rank_test [FiniteDimensional ℂ X] (u : I → X) (x : X) :
    x ∈ Submodule.span ℂ (range u) ↔
      finrank ℂ (Submodule.span ℂ (range u)) =
        finrank ℂ (Submodule.span ℂ (range (appendVector u x))) := by
  have le : Submodule.span ℂ (range u) ≤ Submodule.span ℂ (range (appendVector u x)) := by
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨some i,rfl⟩
  constructor
  · intro m
    have rev : Submodule.span ℂ (range (appendVector u x)) ≤ Submodule.span ℂ (range u) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨_|i,rfl⟩
      · exact m
      exact Submodule.subset_span (mem_range_self i)
    rw [le_antisymm le rev]
  intro e
  rw [Submodule.eq_of_le_of_finrank_eq le e]
  exact Submodule.subset_span ⟨none,rfl⟩

theorem generic_test [FiniteDimensional ℂ X] {u : Point κ → I → X} {x : Point κ → X}
    (h : ∀ i, Varies (fun φ => u φ i)) (a : Varies x) :
    ∃ P : Prop, Generic fun φ => x φ ∈ Submodule.span ℂ (range (u φ)) ↔ P := by
  have k (i : Option I) : Varies (fun φ => appendVector (u φ) (x φ) i) := by
    cases i
    · exact a
    exact h _
  obtain ⟨d,p⟩ := rank_open (u := u) h
  obtain ⟨e,q⟩ := rank_open (u := fun φ => appendVector (u φ) (x φ)) k
  exact ⟨d=e,(p.and q).mono fun φ t => by rw [rank_test,t.1,t.2]⟩

theorem membership [FiniteDimensional ℂ X] {u : Point κ → I → X} {x : Point κ → X}
    (h : ∀ i, Varies (fun φ => u φ i)) (a : Varies x) :
    ∃ m χ, x (atTime κ m) ∈ Submodule.span ℂ (range (u (atTime κ m))) ↔
      x (atRoots κ χ) ∈ Submodule.span ℂ (range (u (atRoots κ χ))) := by
  obtain ⟨_,t⟩ := generic_test (u := u) h a
  obtain ⟨m,χ,b,c⟩ := t.pair
  exact ⟨m,χ,b.trans c.symm⟩

theorem generic_membership [FiniteDimensional ℂ X] {u : Point κ → I → X} {x : Point κ → X}
    (h : ∀ i, Varies (fun φ => u φ i)) (a : Varies x)
    (e : ∀ χ, x (atRoots κ χ) ∈ Submodule.span ℂ (range (u (atRoots κ χ)))) :
    Generic fun φ => x φ ∈ Submodule.span ℂ (range (u φ)) := by
  obtain ⟨_,t⟩ := generic_test (u := u) h a
  obtain ⟨_,χ,_,y⟩ := t.pair
  exact t.mono fun _ k => k.mpr (y.mp (e χ))

end CatLib.Frobenius.Growth.Torus
