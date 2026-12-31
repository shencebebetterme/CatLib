/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 20:48:59 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SheetDescent

/-! # Descent of the one-cusp purity criterion. -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Pencil
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F G : Type} [Group F] [TopologicalSpace F] [Group G] [TopologicalSpace G]
    {x : F}


open External.Companion External.Companion.Weights Module
namespace Chart
variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {ℓ p : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
  (D : Chart x G)


open Growth

/-- Only one cusp is required. The return operator has a fixed cyclic vector
and its determinant has complex absolute value one. -/
def Test (κ : ℂ ≃+* PadicAlgCl ℓ) (p : ℕ) (x : F) (α : F →* F) : Prop :=
  ∀ (W : Type) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (τ : Representation ℂ F W) (z : W) (L : End ℂ W) (k : ℕ), 0 < k →
    PlaceContinuous κ.toRingHom τ → Avoids κ p τ →
    Spanning τ z → τ x ^ k = 1 → L z = z → ‖LinearMap.det L‖ = 1 →
    (∀ g, L * τ g = τ (α g) * L) → τ.IsSemisimpleRepresentation

theorem prod_lower {S : Multiset ℂ} (h : ∀ z ∈ S, 1 ≤ ‖z‖) : 1 ≤ ‖S.prod‖ := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.prod_cons,norm_mul]
    exact one_le_mul_of_one_le_of_one_le (h a (Multiset.mem_cons_self ..))
      (ih fun z hz => h z (Multiset.mem_cons_of_mem hz))

variable [FiniteDimensional ℂ V]

theorem det_lower {u : End ℂ V} (h : LowerBound u) : 1 ≤ ‖LinearMap.det u‖ := by
  rw [End.det_eq_prod_roots_charpoly_of_splits (IsAlgClosed.splits _)]
  exact prod_lower h

theorem of_lower {u : End ℂ V} (h : LowerBound u) (d : ‖LinearMap.det u‖ = 1) :
    UpperBound u := by
  intro z hz
  rw [End.det_eq_prod_roots_charpoly_of_splits (IsAlgClosed.splits _),
    ← Multiset.cons_erase hz,Multiset.prod_cons,norm_mul] at d
  exact (le_mul_of_one_le_right (norm_nonneg z)
    (prod_lower fun x hx => h x (Multiset.mem_of_mem_erase hx))).trans d.le

theorem unit {u : End ℂ V} (d : ‖LinearMap.det u‖ = 1) : IsUnit u :=
  (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
    (fun h => zero_ne_one (norm_zero.symm.trans ((congrArg norm h.symm).trans d))))

variable {D} {α : F →* F} {σ : G →* G} [IsTopologicalGroup F]
    {ρ : Representation ℂ G V} {z : V}

theorem Compatible.splitting (h : D.Compatible α σ) (s : Surjective α)
    (test : ∀ k : ℕ, 0 < k → Test κ p x (Pencil.power α k))
    (c : PlaceContinuous κ.toRingHom ρ) (a : Avoids κ p (D.action ρ))
    (d : ∀ g, ‖LinearMap.det (ρ g)‖ = 1) (b : Spanning ρ z)
    (u : ∀ k : ℕ, 0 < k → ∀ v : G, ∃ L : End ℂ V,
      L z = z ∧ ‖LinearMap.det L‖ = 1 ∧
      ∀ g, L * ρ g = ρ (v * Pencil.power σ k g * v⁻¹) * L) :
    ρ.IsSemisimpleRepresentation := by
  obtain ⟨k,hk,r⟩ := h.power s
  obtain ⟨v,l,one,m⟩ := r.steps
  obtain ⟨L,fix,det,e⟩ := u k hk v
  obtain ⟨j,pos,q⟩ := D.finite_order ρ
  exact D.descends (test k hk _ (D.action ρ) (Pi.single D.base z) (diagonal ρ l L) j pos
    (D.continuous c) a (D.spanning b) q (diagonal_single one fix) (diagonal_det l d det)
    (diagonal_action r m e))

end Chart

end CatLib.Frobenius.Pencil
