/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 18:53:20 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ResidualRootLifts

/-! # A cusp of the special line testing a whole finite slice -/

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

variable {l L : Type} [Field l] [Field L] [Algebra l L] {z : L}
variable {P : ProfiniteGrp.{0}} {p : ℕ} {π : Γ k x →* P}
  {H C : OpenNormalSubgroup P}
variable {b : Fiber V W x l z} {η : Γ l z →* P}

namespace Coord

variable (c : Coord x t)
include c

theorem root_mem (g : Gauss V W (pt x)) (pos : 0 < m) (e : y^m = t) : y ∈ W := by
  rw [← W.valuation_le_one_iff,← pow_le_one_iff_of_nonneg zero_le pos.ne',← map_pow,e,
    unit_val (c.gauss g)]

theorem choose [IsAlgClosed N] (g : Gauss V W (pt x)) (pos : 0 < m) :
    ∃ y : W, y.val^m = t := by
  obtain ⟨y,e⟩ := IsAlgClosed.exists_pow_nat_eq t pos
  exact ⟨⟨y,c.root_mem g pos e⟩,e⟩

end Coord

namespace Slice
variable (D : Slice π C) (c : Coord x t)

theorem coord_preimage (c : Coord x t) : ∃ T, Coord D.X T ∧ D.i T = t := by
  cases c
  · exact ⟨D.X,.zero,rfl⟩
  · exact ⟨1-D.X,.one,by rw [map_sub,map_one,D.val_X]⟩
  exact ⟨D.X⁻¹,.infinity,by rw [map_inv₀,D.val_X]⟩

variable [IsGalois (Base k x) N] [IsAlgClosed k] [IsAlgClosed N] [CharZero k]
  [CharP (ResidueField V) p] [Infinite (ResidueField V)]

variable (a : Model p V W π) (s : Stage p N H C m) (b : Fiber V W x l z)

include a s c

theorem at_point (h : constants k U) (v : U.valuation t < 1)
    (y : W) (root : y.val ^ m = t) :
    ∃ R : ValuationSubring L, constants l R ∧ R.valuation (b.red y) < 1 ∧
      ∀ (α : RingAut D.L) (r : V →+* V) (q : ℕ) (β : RingAut L), Acts D.X α r q →
        (∀ u, U.valuation (D.i u) < 1 → U.valuation (D.i (α u)) < 1) →
        (∀ d, β (algebraMap l L d) = algebraMap l L (d^q)) →
        (∀ u : D.L, ∀ w : W, D.i u = y.val → D.i (α u) = w.val → b.red w = β (b.red y)) →
        AtCusp R q β → Paired (D.reduced b) α β := by
  have := D.finite
  have F := D.model s a
  obtain ⟨T,coord,eq⟩ := D.coord_preimage c
  let Y : D.L := ⟨_,D.root s a.toTower a.tr c root⟩
  have p : Y ^ m = T := D.i.injective (by rw [map_pow,eq]; exact root)
  have zt : Over D.τ (Base k T) := by
    change Over D.τ (fixedField k (pt T))
    rw [← coord.field]
    exact F.gal
  have nz : T ≠ 0 := fun j => coord.trans F.tr (by rw [j]; exact isAlgebraic_zero)
  have tY := tame_root zt nz s.pos (D.pow s) p
  have hz : (U.comap D.i).valuation T < 1 := by rw [small_preimage,eq]; exact v
  obtain ⟨R,k',j,mv⟩ := F.prescribed a.cof coord s.pos p tY (U := U.comap D.i) h hz (D.reduced b)
  refine ⟨R,fun d => ?_,?_,fun α r q β d e f t' w => ?_⟩
  · obtain ⟨u,rfl⟩ := b.e.surjective d
    rw [← D.reduced_const b F.gauss]
    exact k' _
  · let u : W.comap D.i := ⟨Y,y.2⟩
    have eq : D.reduced b (residue _ u) = b.red y := D.reduced_eq b u
    rw [← eq]
    exact j u rfl
  refine ⟨d.stable F.gal F.gauss (F.stable a.cof),mv α r q β d ?_ ?_ ?_ w.power⟩
  · intro u m
    rw [small_preimage] at m ⊢
    exact e u m
  · intro u
    rw [D.reduced_const b F.gauss,f,map_pow]
  intro u u' a' e'
  rw [D.reduced_eq,D.reduced_eq,show inside W D.i u = y from Subtype.ext (congrArg D.i a')]
  exact t' Y _ rfl (congrArg D.i e')

end Slice

end CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
