/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 03:52:44 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.SynchronizedInterpolation

/-! # Interpolation for virtually abelian actions at prescribed places
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth.Torus
open Module Filter Topology Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 670000

open External.Companion External.Companion.Weights Association Sphere
open scoped TensorProduct
variable {ℓ r n k m : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
    {V W G : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {σ : GroupOf r n →ₜ* GroupOf r n} {R : Representation ℂ (GroupOf r n) V}
    {T : Representation ℂ (GroupOf r n) W}
    {A : Representation ℂ (Ordered r n) V} {B : Representation ℂ (Ordered r n) W}


open groupCohomology Hodge Hodge.Weighted External
variable {U : Type} [AddCommGroup U] [Module ℂ U]
  {π : Representation ℂ G V} {τ : Representation ℂ G W} {η : Representation ℂ G U}
  {μ : Hodge.Weighted.Weights (Ordered r 4)}

variable [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]

variable {p : ℕ} {D : Pencil.Chart Growth.first (GroupOf r n)} {f : FreePair}


theorem finite_interpolable (h : (range A).Finite) : Interpolable A :=
  recurrent (RepresentationTheory.semisimple_of_finite_image A h) (finite_good h)

theorem Diagonal.interpolable_at {I F : Type} [Group F] [TopologicalSpace F]
    [DiscreteTopology F] [Finite F] [Finite I] {b : Basis I ℂ V} {q : GroupOf r n →ₜ* F}
    (d : Diagonal κ q R b) (o : Surjective q) (hr : 0 < r) :
    InterpolableAt κ (discrete R) := by
  obtain ⟨m,h⟩ := eventually_atTop.mp (eventually_avoids (perm_cont κ q))
  refine ⟨R,d.cont,rfl,m,?_⟩
  filter_upwards [close_splits q] with f a
  intro p D σ t w ne hp
  have e := t.fixes_quotient q a
  obtain ⟨k,hk,y⟩ := kernel_weights t hr w ne (perm_cont κ q) (h p hp w.1)
    (fun g => perm_eq (e g))
  refine ⟨k,hk,fun i hi => ?_⟩
  obtain ⟨Y,v,j,l⟩ := d.family ((expands_of_kernel o e hk y).multiple hi)
  exact ⟨Y,v,mul_pos hk hi,fun t => by rw [j]; exact Summand.refl _,
    fun χ => ⟨RepresentationTheory.semisimple_of_finite_image _ (l χ),finite_at κ (l χ)⟩⟩

theorem VirtuallyAbelian.interpolable_at (h : VirtuallyAbelian A)
    (s : A.IsSemisimpleRepresentation) (hr : 0 < r) (u : PlaceBounded κ.toRingHom A) :
    InterpolableAt κ A := by
  have := ordered_fg r n
  obtain ⟨H,v,f,I,m,b,y⟩ := h.basis s
  obtain ⟨R,c,e⟩ := extend_bounded κ A u
  obtain ⟨N,d⟩ := diagonal_neighborhood (R := R) (H := H) (b := b) c
    (by rw [show R.comp (External.Companion.incl _) = A from e]; exact y)
  have := QuotientGroup.discreteTopology N.isOpen
  have := Subgroup.quotient_finite_of_isOpen _ N.isOpen
  rw [← e]
  exact d.interpolable_at (QuotientGroup.mk'_surjective _) hr

theorem VirtuallyAbelian.interpolable (h : VirtuallyAbelian A)
    (s : A.IsSemisimpleRepresentation) (hr : 0 < r) : Interpolable A := by
  have := ordered_fg r n
  obtain ⟨Q,j,z⟩ := generator_test A
  exact ⟨Q,j,fun ℓ _ κ u => h.interpolable_at s hr (z ℓ κ u)⟩

end CatLib.Frobenius.Growth.Torus
