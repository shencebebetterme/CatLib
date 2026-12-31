/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 03:48:53 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.TensorOrbits

/-! # Actions with recurrent specializations

A representation admits interpolation at a place if, after the choice
of arithmetic action, a family recovers its translates at the time samples
and is semisimple and recurrent at the torsion points.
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


/-- The auxiliary prime may be chosen large and the arithmetic word
may be chosen close to the identity, uniformly across a finite list. -/
def InterpolableAt (κ : ℂ ≃+* PadicAlgCl ℓ) (A : Representation ℂ (Ordered r n) V) :=
  ∃ R : Representation ℂ (GroupOf r n) V, PlaceContinuous κ.toRingHom R ∧ discrete R = A ∧
    ∃ m : ℕ, ∀ᶠ f in 𝓝 (1 : FreePair), ∀ p D σ, Testing κ p r n D f σ →
      D.GoodPrime p → ℓ ≠ p → m ≤ p → ∃ k : ℕ, 0 < k ∧
        ∀ i : ℕ, 0 < i → Nonempty (Interpolation κ σ R (k*i))

def Interpolable (A : Representation ℂ (Ordered r n) V) :=
  ∃ S : Set ℂ, S.Finite ∧ ∀ (ℓ : ℕ) [Fact ℓ.Prime] (κ : ℂ ≃+* PadicAlgCl ℓ),
    (∀ x ∈ S, ‖κ x‖ ≤ 1) → InterpolableAt κ A

variable {I F : Type} [Group F] [TopologicalSpace F] [Finite F] [Finite I] [DiscreteTopology F]
  {b : Basis I ℂ W} {q : GroupOf r n →ₜ* F}

theorem of_diagonal (hr : 0 < r) (s : A.IsSemisimpleRepresentation)
    (l : RecurrentAt κ A) (d : Diagonal κ q T b) (o : Surjective q) :
    InterpolableAt κ (A.tprod (discrete T)) := by
  have z := l
  obtain ⟨R,c,rfl,u⟩ := l
  obtain ⟨m,h⟩ := eventually_atTop.mp (eventually_avoids (perm_cont κ q))
  refine ⟨_,tensor_cont c d.cont,rfl,m,?_⟩
  filter_upwards [u,close_splits q] with f v a
  intro p D σ t w ne hp
  have e := t.fixes_quotient q a
  obtain ⟨k,hk,y⟩ := kernel_weights t hr w ne (perm_cont κ q) (h p hp w.1)
    (fun g => perm_eq (e g))
  exact mixed_orbit s z (v p D σ t) d (expands_of_kernel o e hk y)

theorem mixed_at (hr : 0 < r) (s : A.IsSemisimpleRepresentation) (l : RecurrentAt κ A)
    (t : B.IsSemisimpleRepresentation) (h : VirtuallyAbelian B)
    (u : PlaceBounded κ.toRingHom B) : InterpolableAt κ (A.tprod B) := by
  have := ordered_fg r n
  obtain ⟨H,v,f,I,m,b,y⟩ := h.basis t
  obtain ⟨T,c,e⟩ := extend_bounded κ B u
  obtain ⟨N,d⟩ := diagonal_neighborhood (R := T) (H := H) (b := b) c
    (by rw [show T.comp (External.Companion.incl _) = B from e]; exact y)
  have := QuotientGroup.discreteTopology N.isOpen
  have := Subgroup.quotient_finite_of_isOpen _ N.isOpen
  rw [← e]
  exact of_diagonal hr s l d (QuotientGroup.mk'_surjective _)

theorem mixed (hr : 0 < r) (s : A.IsSemisimpleRepresentation) (l : RecurrentPlaces A)
    (t : B.IsSemisimpleRepresentation) (h : VirtuallyAbelian B) :
    Interpolable (A.tprod B) := by
  have := ordered_fg r n
  obtain ⟨P,i,a⟩ := l
  obtain ⟨Q,j,z⟩ := generator_test B
  exact ⟨P ∪ Q,i.union j,fun ℓ _ κ u =>
    mixed_at hr s (a ℓ κ fun x w => u x (.inl w)) t h (z ℓ κ fun x w => u x (.inr w))⟩


omit [FiniteDimensional ℂ V] in
theorem recurrent_at (s : A.IsSemisimpleRepresentation) (a : RecurrentAt κ A) :
    InterpolableAt κ A := by
  have l := a
  obtain ⟨R,c,rfl,u⟩ := a
  refine ⟨R,c,rfl,0,?_⟩
  filter_upwards [u] with f v
  intro p D σ t _ _ _
  obtain ⟨k,hk,L,z,w⟩ := v p D σ t
  refine ⟨k,hk,fun i hi => ⟨⟨fun _ => discrete R,fun _ _ => Varies.const _,
    mul_pos hk hi,fun j => ?_,fun _ => ⟨s,l⟩⟩⟩⟩
  apply Summand.of_unit (z.pow (i*j))
  intro g
  rw [translate_apply,mul_assoc k i]
  exact return_multiple w (i*j) _

omit [FiniteDimensional ℂ V] in
theorem recurrent (s : A.IsSemisimpleRepresentation) (a : RecurrentPlaces A) :
    Interpolable A := by
  obtain ⟨P,f,e⟩ := a
  exact ⟨P,f,fun ℓ _ κ h => recurrent_at s (e ℓ κ h)⟩
end CatLib.Frobenius.Growth.Torus
