/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 03:48:11 +08:00
-/
module
public import CatLib.FusionCategory.Frobenius.OrderedSummands

/-! # Interpolation of a recurrent action tensored with a diagonal action

A common multiple accounts for the return of the first tensor factor
and the expansions of all characters of the second.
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

/-- The same domain parametrizes two kinds of specializations.
The time samples contain translates of the system. At torsion points
the whole family admits recurrent comparison. -/
structure Interpolation (κ : ℂ ≃+* PadicAlgCl ℓ) (σ : GroupOf r n →ₜ* GroupOf r n)
    (R : Representation ℂ (GroupOf r n) V) (k : ℕ) where
  action : Point κ → Representation ℂ (Ordered r n) V
  varies : VariesAction action
  pos : 0 < k
  time : ∀ j, Summand (translate σ R (k*j)) (action (atTime κ j))
  roots : ∀ χ, (action (atRoots κ χ)).IsSemisimpleRepresentation ∧
    RecurrentAt κ (action (atRoots κ χ))

omit [FiniteDimensional ℂ V] [FiniteDimensional ℂ W] in
theorem translated_tensor {u : End ℂ V} (a : IsUnit u)
    (e : ∀ g, u * R g = R (σ^[m] g) * u) (T : Representation ℂ (GroupOf r n) W) :
    Summand (translate σ (R.tprod T) m) ((discrete R).tprod (translate σ T m)) := by
  apply Summand.of_unit (tensor_unit a (isUnit_one (M := End ℂ W)))
  intro g
  have j := tensor_relation (e (External.Companion.incl _ g))
    (show 1 * translate σ T m g = translate σ T m g * 1 by rw [one_mul,mul_one])
  change _ = TensorProduct.map (translate σ R m g) (translate σ T m g) * _
  rw [translate_apply (R := R)]
  exact j

theorem finite_at (κ : ℂ ≃+* PadicAlgCl ℓ) (h : (range A).Finite) : RecurrentAt κ A := by
  obtain ⟨R,c,e,_,t⟩ := finite_prepared κ A h
  exact Transportable.recurrent ⟨R,c,e,t⟩

variable {I F : Type} [Group F] [TopologicalSpace F] [Finite F] [Finite I]
  {b : Basis I ℂ W} {q : GroupOf r n →ₜ* F}

theorem mixed_orbit (s : (discrete R).IsSemisimpleRepresentation)
    (l : RecurrentAt κ (discrete R)) (h : Returns σ R)
    (d : Diagonal κ q T b) (e : ExpandsOver κ q σ k) :
    ∃ m : ℕ, 0 < m ∧ ∀ i : ℕ, 0 < i → Nonempty (Interpolation κ σ (R.tprod T) (m*i)) := by
  obtain ⟨u,hu,L,z,w⟩ := h
  refine ⟨k*u,mul_pos e.pos hu,fun i hi => ?_⟩
  obtain ⟨Y,v,t,f⟩ := d.family ((e.multiple hu).multiple hi)
  refine ⟨⟨fun φ => (discrete R).tprod (Y φ),tensor_varies _ v,
    mul_pos (mul_pos e.pos hu) hi,fun j => ?_,fun χ => ?_⟩⟩
  · rw [t]
    have g := return_multiple w (k*i*j)
    rw [← mul_assoc,← mul_assoc,mul_comm u k] at g
    exact translated_tensor (z.pow _) g T
  exact ⟨Boundary.tensor_semisimple s (RepresentationTheory.semisimple_of_finite_image _ (f χ)),
    tensor_recurrent l (finite_at κ (f χ))⟩

end CatLib.Frobenius.Growth.Torus
