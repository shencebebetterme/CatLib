/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 03:27:13 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.VirtuallyAbelian
public import CatLib.FusionCategory.Frobenius.FiniteBoundaryDetection

/-! # Boundary detection for virtually abelian monodromy

On at least five active marks, local exactness forces global exactness
for semisimple coefficients whose image is virtually abelian. There is
no finiteness condition on the eigenvalues of arbitrary group elements.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth.Torus
open Module Filter Topology Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 670000

open External.Companion External.Companion.Weights
variable {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {G F I V : Type} [Group G] [Group F] [AddCommGroup V] [Module ℂ V]
    {b : Basis I ℂ V} {τ : Representation ℂ G V}


theorem VirtuallyAbelian.pull (h : VirtuallyAbelian τ) (s : F →* G) :
    VirtuallyAbelian (τ.comp s) := by
  obtain ⟨H,m,p⟩ := h
  exact ⟨H.comap s,inferInstance,fun _ x _ y => p _ x _ y⟩

theorem VirtuallyAbelian.of_pull {s : F →* G} (t : Surjective s)
    (h : VirtuallyAbelian (τ.comp s)) : VirtuallyAbelian τ := by
  obtain ⟨H,m,p⟩ := h
  refine ⟨H.map s,Subgroup.FiniteIndex.map_of_surjective H t,?_⟩
  rintro _ ⟨g,hg,rfl⟩ _ ⟨v,hv,rfl⟩
  exact p g hg v hv

theorem VirtuallyAbelian.sub {W : Type} [AddCommGroup W] [Module ℂ W] {π : Representation ℂ G W}
    (h : VirtuallyAbelian τ) (i : W →ₗ[ℂ] V) (e : Injective i)
    (p : ∀ g x, i (π g x) = τ g (i x)) : VirtuallyAbelian π := by
  obtain ⟨H,m,t⟩ := h
  refine ⟨H,m,fun g hg w hw => LinearMap.ext fun v => e ?_⟩
  rw [End.mul_apply,End.mul_apply,p,p,p,p,← End.mul_apply,← End.mul_apply,(t g hg w hw).eq]

open Sphere Association External Boundary Disk.Cuts
variable {r n : ℕ} {A : Finset ℕ} [FiniteDimensional ℂ V]
    {π : Representation ℂ (Ordered r n) V}

theorem VirtuallyAbelian.realize (h : VirtuallyAbelian π) (s : π.IsSemisimpleRepresentation) :
    ∃ (ℓ : ℕ) (_ : Fact ℓ.Prime) (κ : ℂ ≃+* PadicAlgCl ℓ)
      (ρ : Representation ℂ (GroupOf r n) V) (I : Type) (_ : Finite I) (b : Basis I ℂ V)
      (N : OpenNormalSubgroup (GroupOf r n)), discrete ρ = π ∧
        Diagonal κ (⟨QuotientGroup.mk' N.toSubgroup,QuotientGroup.continuous_mk⟩ :
          GroupOf r n →ₜ* (GroupOf r n ⧸ N.toSubgroup)) ρ b := by
  have := ordered_fg r n
  obtain ⟨H,t,w,I,m,b,e⟩ := h.basis s
  obtain ⟨ℓ,pr,κ,k⟩ := common_bounded (fun _ : Unit => π)
  obtain ⟨ρ,c,y⟩ := extend_bounded κ π (k ())
  obtain ⟨N,d⟩ := diagonal_neighborhood (R := ρ) (κ := κ) (H := H) (b := b) c
    (show diagonalOn H b (External.Companion.pull ρ (External.Companion.incl _)) by rw [y]; exact e)
  exact ⟨ℓ,pr,κ,ρ,I,m,b,N,y,d⟩

theorem VirtuallyAbelian.fan (h : VirtuallyAbelian π) (s : π.IsSemisimpleRepresentation)
    (a : WeightedOrdered r n) (hr : 0 < r) : FanDetection π := by
  obtain ⟨ℓ,pr,κ,ρ,I,m,b,N,rfl,d⟩ := h.realize s
  have := QuotientGroup.discreteTopology N.isOpen
  have := Subgroup.quotient_finite_of_isOpen _ N.isOpen
  exact d.fan (QuotientGroup.mk'_surjective _) a hr

theorem VirtuallyAbelian.simple_boundary (a : WeightedOrdered r A.card) (hr : 0 < r)
    (ok : A ⊆ Finset.Icc 1 n) (size : 5 ≤ A.card)
    (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 A)) [FiniteDimensional ℂ B]
    (irr : B.ρ.IsIrreducible) (h : VirtuallyAbelian B.ρ) :
    JointOn (fun f : OrderedFace n A => (f.cut r).subtype) B := by
  apply joint_of_active_fans ok size B irr
  intro σ d
  have i : σ.IsIrreducible := irreducible_of_pull (Delete.active r ok)
    (show Representation.IsIrreducible (σ.comp (Delete.active r ok)) by rw [d]; exact irr)
  have s : σ.IsSemisimpleRepresentation := by
    rw [Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule]
    have : IsSimpleModule (MonoidAlgebra ℂ (Ordered r A.card)) σ.asModule := inferInstance
    infer_instance
  exact (VirtuallyAbelian.of_pull (τ := σ) (Delete.active_onto r ok)
    (by rw [d]; exact h)).fan s a hr

theorem VirtuallyAbelian.boundary (a : WeightedOrdered r A.card) (hr : 0 < r)
    (ok : A ⊆ Finset.Icc 1 n) (size : 5 ≤ A.card)
    (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 A)) [FiniteDimensional ℂ B]
    (s : B.ρ.IsSemisimpleRepresentation) (h : VirtuallyAbelian B.ρ) :
    JointOn (fun f : OrderedFace n A => (f.cut r).subtype) B :=
  joint_of_simple_subrepresentations _ B s fun C _ irr i e w =>
    simple_boundary a hr ok size C irr (h.sub i e w)

end CatLib.Frobenius.Growth.Torus
