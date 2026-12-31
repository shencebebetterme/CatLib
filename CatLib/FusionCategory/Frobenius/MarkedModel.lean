/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 18:41:07 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedInertia

/-! # A cofinal system of marked covers with good reduction -/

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

structure Model (p : ℕ) (V : ValuationSubring k) (W : ValuationSubring N) (π : Γ k x →* P)
    : Prop extends Tower p π where
  tr : Transcendental k x
  gauss : Gauss V W (pt x)
  cof : Cofinal V

namespace Slice
variable (D : Slice π C) [IsGalois (Base k x) N] [IsAlgClosed k]

theorem root (s : Stage p N H C m) (a : Tower p π) (tr : Transcendental k x)
    (c : Coord x t) (e : y^m = t) : y ∈ D.L := by
  have nz : y ≠ 0 := fun h => c.trans tr (by
    rw [← e,h,zero_pow s.pos.ne']
    exact isAlgebraic_zero)
  have mem : y^m ∈ Base k x := by
    rw [e,Base,c.field]
    exact adjoin _ _
  have u (U : ValuationSubring N) (v : U.valuation x = 1) (w : U.valuation (1-x) = 1) :
      U.valuation (y^m) = 1 := by
    rw [e]
    cases c
    · exact v
    · exact w
    rw [map_inv₀,v,inv_one]
  apply (D.mem _).mpr
  intro g h
  exact (IntermediateField.mem_fixedField_iff _ _).mp (s.root a nz mem u) g ((cut_eq g).mp h)

variable [IsAlgClosed N] [CharZero k] [CharP (ResidueField V) p] [Infinite (ResidueField V)]

theorem model (s : Stage p N H C m) (a : Model p V W π) :
    Layer V (W.comap D.i) D.τ D.X := by
  have := D.finite
  have : Fact p.Prime := ⟨a.prime⟩
  obtain ⟨y,e⟩ := IsAlgClosed.exists_pow_nat_eq x s.pos
  obtain ⟨z,f⟩ := IsAlgClosed.exists_pow_nat_eq (1-x) s.pos
  let Y : D.L := ⟨_,D.root s a.toTower a.tr .zero e⟩
  let Z : D.L := ⟨_,D.root s a.toTower a.tr .one f⟩
  refine layer D.gal (D.trans a.tr) (D.at_gauss a.gauss) s.pos s.cop (D.pow s)
    (y := Y) (u := Z) ?_ ?_ (D.unram a.toTower)
  · exact Subtype.ext e
  exact Subtype.ext f

theorem preserves (s : Stage p N H C m) (a : Model p V W π) (g : Γ k x) {v : N} (z : v ∈ D.L) :
    g v ∈ W ↔ v ∈ W := by
  have := D.finite
  have h := (D.model s a).stable a.cof
  have f (b : Γ k x) (y : D.L) (m : D.i y ∈ W) : b (D.i y) ∈ W := by
    rw [← D.action_eq]
    exact h (D.π b) y m
  let y : D.L := ⟨v,z⟩
  refine ⟨fun e => ?_,f g y⟩
  have u : D.i (D.τ (D.π g) y) ∈ W := by rw [D.action_eq]; exact e
  have l := f g⁻¹ _ u
  rw [D.action_eq,← AlgEquiv.mul_apply,inv_mul_cancel,AlgEquiv.one_apply] at l
  exact l

theorem small (s : Stage p N H C m) (a : Model p V W π) (g : Γ k x) {v : N} (z : v ∈ D.L) :
    (W.comap g.toRingHom).valuation v < 1 ↔ W.valuation v < 1 := by
  have e : (W.comap g.toRingHom).comap D.i = W.comap D.i :=
    SetLike.ext fun y => D.preserves s a g y.2
  let y : D.L := ⟨v,z⟩
  have h := small_preimage (W := W.comap g.toRingHom) D.i y
  rw [e,small_preimage] at h
  exact h.symm

end Slice

theorem lifts_available (g : Gauss V W (pt x)) [Infinite (ResidueField V)] (b : Γ k x) :
    ∃ S : Set N, S.Infinite ∧ available (motion π C) W S ∧
      available (motion π C) (W.comap b.toRingHom) S := by
  obtain ⟨S,i,h,u,d⟩ := g.constants (ρ := action (Base k x)) (fun c a => fixes_scalar a c)
  have v : S ⊆ invariants (motion π C) := fun _ t j => h t j.val
  refine ⟨S,i,⟨v,u,d⟩,v,fun z t => ?_,fun z t y w n => ?_⟩
  · rw [comap_unit,show b.toRingHom z = z from h t b]
    exact u _ t
  rw [comap_unit,map_sub,show b.toRingHom z = z from h t b,show b.toRingHom y = y from h w b]
  exact d z t y w n

variable [IsGalois (Base k x) N] [IsAlgClosed k] [IsAlgClosed N] [CharZero k]
  [CharP (ResidueField V) p] [Infinite (ResidueField V)]

theorem Model.finite_lift (a : Model p V W π) (H : OpenNormalSubgroup P) (g : Γ k x) :
    ∃ b : Γ k x, (∀ z, b z ∈ W ↔ z ∈ W) ∧ (π g)⁻¹ * π b ∈ H := by
  obtain ⟨C,m,s⟩ := a.stage H
  obtain ⟨D⟩ := slice π C
  have := motion_compact a.toTower C
  obtain ⟨S,i,h,w⟩ := lifts_available (π := π) (C := C) a.gauss g
  obtain ⟨j,e⟩ := conjugate_rings h w i motion_local (fun _ t =>
    (D.small s a g (motion_inv D t)).symm)
  refine ⟨g*j.val,e,?_⟩
  rw [map_mul,inv_mul_cancel_left]
  exact s.le ((cut_eq _).mp j.2)


end CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
