/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 18:42:03 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedModel

/-! # The decomposition group maps onto the full tame quotient -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
open Function Set Arrangement MvPolynomial IsLocalRing
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 840000

variable {k N G : Type} [Field k] [Field N] [Algebra k N] [Group G]
    {V : ValuationSubring k} {W U : ValuationSubring N} {ρ : G →* RingAut N}
    {x t y u r : N} {m : ℕ}

variable {P : ProfiniteGrp.{0}} {p : ℕ} {π : Γ k x →* P}
  {H C : OpenNormalSubgroup P}

theorem closed_all {A B : Type} [TopologicalSpace A] {r : A → B → Prop}
    (h : ∀ b, IsClosed {a | r a b}) : IsClosed {a | ∀ b, r a b} := by
  rw [ofPred_forall]
  exact isClosed_iInter h

theorem closed_orbit {A B : Type} [TopologicalSpace A] {u : A → B}
    (h : IsLocallyConstant u) (r : B → Prop) : IsClosed {a | r (u a)} :=
  isOpen_compl_iff.mp (h {b | ¬r b})

def decomposition (k : Type) [Field k] [Algebra k N] (x : N) (W : ValuationSubring N) :
    Subgroup (Γ k x) where
  carrier := {g | ∀ z, g z ∈ W ↔ z ∈ W}
  one_mem' := fun _ => Iff.rfl
  mul_mem' := fun {g h} a b z => (a _).trans (b z)
  inv_mem' := by
    intro g a z
    change g.symm z ∈ W ↔ z ∈ W
    rw [← a (g.symm z),g.apply_symm_apply]

theorem dec_closed [IsGalois (Base k x) N] :
    IsClosed (decomposition k x W : Set (Γ k x)) :=
  closed_all (r := fun g : Γ k x => fun z => g z ∈ W ↔ z ∈ W) (fun z =>
    closed_orbit (Affine.generic_locally_constant (K := Base k x) z) (fun v => v ∈ W ↔ z ∈ W))

theorem all_open {R : Type} [Group R] [TopologicalSpace R] [IsTopologicalGroup R]
    [CompactSpace R] [TotallyDisconnectedSpace R] [T2Space R] {u : R}
    (h : ∀ M : OpenNormalSubgroup R, u ∈ M) : u = 1 := by
  by_contra e
  obtain ⟨M,v⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_ne_fun continuous_id (continuous_const (y := u))) (show (1:R) ≠ u from Ne.symm e)
  exact (show u ≠ u from v (h M)) rfl

variable [IsGalois (Base k x) N] [IsAlgClosed k] [IsAlgClosed N] [CharZero k]
  [CharP (ResidueField V) p] [Infinite (ResidueField V)]

namespace Model
variable (a : Model p V W π)
include a

/-- The geometric projection remains onto after imposing the vertical place. -/
theorem onto (y : P) : ∃ g ∈ decomposition k x W, π g = y := by
  obtain ⟨z,rfl⟩ := a.surj y
  change π z ∈ π '' (decomposition k x W : Set (Γ k x))
  by_contra h
  have c := (dec_closed (k := k) (x := x) (W := W)).isCompact.image a.continuous
  obtain ⟨H,l⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (c.isClosed.isOpen_compl.preimage (continuous_const (y := π z) |>.mul continuous_id))
    (show π z * 1 ∉ π '' (decomposition k x W : Set (Γ k x)) by simpa only [mul_one] using h)
  obtain ⟨g,y,v⟩ := a.finite_lift H z
  exact l v ⟨g,y,(mul_inv_cancel_left _ _).symm⟩

set_option backward.isDefEq.respectTransparency true in
theorem finite_trivial (s : Stage p N H C m) (D : Slice π C) {g : Γ k x}
    (t : ∀ z ∈ D.L, z ∈ W → W.valuation (g z-z) < 1) : π g ∈ C := by
  apply (D.detects a.toTower g).mp
  refine (D.model s a).vertical (D.π g) ?_
  intro z hz
  rw [small_preimage,map_sub,D.action_eq]
  have h : z ∈ W.comap D.i := bounded_le (ρ := D.τ) (W := W.comap D.i) hz
  exact t (D.i z) z.property h

theorem unramified {g : Γ k x} (t : ∀ z ∈ W, W.valuation (g z-z) < 1) : π g = 1 := by
  apply all_open
  intro H
  obtain ⟨C,m,s⟩ := a.stage H
  obtain ⟨D⟩ := slice π C
  exact s.le (a.finite_trivial s D (g := g) (fun z _ => t z))

end Model

end CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
