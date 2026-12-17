/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:20:22 +08:00
-/
module

public import CatLib.HopfAlgebra.Lifting.DividedDifference

/-! # A complete infinitesimal step for the coproduct

With multiplication fixed over the valuation ring, first correct
multiplicativity. The divided difference of the two iterated
coproducts is now a derivation satisfying the pentagon. Its correction
is itself a derivation and hence preserves the improved precision of
multiplicativity.
-/

@[expose] public section
noncomputable section
namespace CatLib.HopfLifting
open Module Coalgebra
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {R k A H : Type*} [CommRing R] [IsDomain R] [Field k] [Ring A] [Algebra R A]
  [Ring H] [HopfAlgebra k H] [FiniteDimensional k H] [IsSemisimpleRing H]
  {π : R →+* k} {t w : R} {r : Reduction π A H}
local notation "A₂" => A ⊗[R] A
local notation "A₃" => (A₂) ⊗[R] A
local notation "Δ" => comul (R := k) (A := H)
local notation "δ" => Bialgebra.comulAlgHom k H
local notation "D₃" => diagonal (Bialgebra.comulAlgHom k H)

theorem coassociative_step
    (hr : ∀ x y, r.f (x*y) = r.f x * r.f y) (h : Residue π t)
    (co : IsCosemisimpleCoalgebra k H) (hw : t ∣ w) (nw : w ≠ 0)
    {d : A →ₗ[R] A₂} (hd : ∀ x, (r.tensor r).f (d x) = (Δ) (r.f x))
    (hm : MultiplicativeMod (w*t) d) (hc : CoassociativeMod w d) :
    ∃ g : A →ₗ[R] A₂, MultiplicativeMod (w*t) g ∧ CoassociativeMod (w*t) g ∧
      ∀ x, Congruent w (g x) (d x) := by
  let := Free.of_basis r.b
  obtain ⟨F,hF⟩ := r.divide w (defect d) hc
  let s := (r.tensor r).tensor r
  obtain ⟨u,hu⟩ := r.descend s F
  have der (x y : H) : u (x*y) = (D₃) x * u y + u x * (D₃) y := by
    refine divided_derivation hr (Reduction.tensor_mul (Reduction.tensor_mul hr hr) hr)
      h nw (hm.rTensor.comp hm) (hm.split.comp hm) hF (ρ := D₃) ?_ ?_ hu x y
    · intro a
      rw [LinearMap.comp_apply, Reduction.rTensor r hd, hd]
      rfl
    · intro a
      rw [LinearMap.comp_apply, Reduction.split r hd, hd, splitLast_diag]
  have pent (x : H) : pentagon (Δ) u x = 0 := by
    obtain ⟨a,rfl⟩ := r.surjective h x
    rw [← Reduction.reduce_pentagon hd (fun x => (hu x).symm), pentagon_divided nw hF, map_zero]
  obtain ⟨v,derv,correct⟩ := correct_obstruction co u der pent
  obtain ⟨V,hV⟩ := r.lift (r.tensor r) h v
  refine ⟨d + w • V, perturb_derivation hr (Reduction.tensor_mul hr hr)
    h hw (ρ := δ) hd hm V v hV derv, ?_, perturb_congruent d V w⟩
  intro x
  have red : s.f (F x + (variation d V x + w • defect V x)) = 0 := by
    rw [map_add, map_add, ← hu, map_smulₛₗ, h.zero_of_dvd hw, zero_smul, add_zero]
    rw [show s.f (variation d V x) = _ from Reduction.reduce_variation hd hV x, correct]
  obtain ⟨z,hz⟩ := (s.kernel h _).mp red
  refine ⟨z, ?_⟩
  change defect (d + w • V) x = _
  rw [defect_perturb, hF, ← smul_add, hz, mul_smul]

/-- Raise the precision of both identities by one power of t. -/
theorem coproduct_step
    (hr : ∀ x y, r.f (x*y) = r.f x * r.f y) (h : Residue π t)
    (co : IsCosemisimpleCoalgebra k H) (hw : t ∣ w) (nw : w ≠ 0)
    {d : A →ₗ[R] A₂} (hd : ∀ x, (r.tensor r).f (d x) = (Δ) (r.f x))
    (hm : MultiplicativeMod w d) (hc : CoassociativeMod w d) :
    ∃ g : A →ₗ[R] A₂, MultiplicativeMod (w*t) g ∧ CoassociativeMod (w*t) g ∧
      ∀ x, Congruent w (g x) (d x) := by
  let := Free.of_basis r.b
  obtain ⟨e,he,hde⟩ := multiplicative_step hr (Reduction.tensor_mul hr hr)
    h hw (ρ := δ) hd nw hm
  have re (x : A) : (r.tensor r).f (e x) = (Δ) (r.f x) :=
    ((hde x).weaken hw).reduce _ h |>.trans (hd x)
  obtain ⟨g,hg,cg,hge⟩ := coassociative_step hr h co hw nw re he (hc.of_congruent hde)
  exact ⟨g,hg,cg,fun x => (hge x).trans (hde x)⟩

end CatLib.HopfLifting
