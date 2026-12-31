/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 18:44:23 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.MarkedDecomposition
public import CatLib.FusionCategory.Frobenius.ClosedResidue

/-! # Residue fields of algebraic extensions of the marked line

Adapted from constantterm/gln, commit 9924a353b78b2920c20fdf585ae0e302d6206451,
AnabelianGeometry/Foundations/Valuations/DecompositionGroup/ResidueAlgebraic.lean
(Apache 2.0, see LICENSES/gln). We allow any field extension and any
field containing the reduced base coefficients. This applies to both
the horizontal and the vertical valuation. -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
open Function Set Arrangement Polynomial IsLocalRing
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 840000

variable {k N G : Type} [Field k] [Field N] [Algebra k N] [Group G]
    {V : ValuationSubring k} {W U : ValuationSubring N} {ρ : G →* RingAut N}
    {x t y u r : N} {m : ℕ}


variable {A : Type} [Field A]

theorem residue_algebraic [Algebra.IsAlgebraic k N] [Algebra A (ResidueField W)]
    (le : ∀ a : W, a.val ∈ (algebraMap k N).range →
      residue W a ∈ (algebraMap A (ResidueField W)).range) :
    Algebra.IsAlgebraic A (ResidueField W) := by
  let j := algebraMap k N
  let D := W.comap j
  let f := (residue W).comp (inside W j)
  let r := algebraMap A (ResidueField W)
  let e := RingEquiv.ofBijective r.rangeRestrict
    ⟨r.rangeRestrict.injective,r.rangeRestrict_surjective⟩
  let t := e.symm.toRingHom.comp (f.codRestrict r.range fun a => le _ ⟨a.val,rfl⟩)
  have comp : r.comp t = f := RingHom.ext fun a => congrArg Subtype.val
    (e.apply_symm_apply ⟨f a,le _ ⟨a.val,rfl⟩⟩)
  constructor
  intro z
  obtain ⟨x,rfl⟩ := residue_surjective z
  let P := minpoly k x.val
  have nz : P ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral _)
  obtain ⟨m,hm,v⟩ := P.support.exists_max_image
    (fun i => W.valuation (j (P.coeff i))) (support_nonempty.mpr nz)
  let c := P.coeff m
  have ne : c ≠ 0 := mem_support_iff.mp hm
  let q := C c⁻¹ * P
  have unit : q.coeff m = 1 := by rw [coeff_C_mul]; exact inv_mul_cancel₀ ne
  have h : (↑q.coeffs : Set k) ⊆ D.toSubring := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_coeffs_iff.mp hy
    change j (q.coeff i) ∈ W
    rw [← W.valuation_le_one_iff,coeff_C_mul,map_mul,map_mul,map_inv₀,map_inv₀,
      inv_mul_le_iff₀ (W.valuation.pos_iff.mpr ((map_ne_zero_iff j j.injective).mpr ne)),mul_one]
    by_cases a : P.coeff i = 0
    · rw [a,map_zero,map_zero]; exact zero_le
    exact v i (mem_support_iff.mpr a)
  let b := q.toSubring D.toSubring h
  have lead : b.coeff m = 1 := Subtype.ext (by rw [coeff_toSubring]; exact unit)
  refine ⟨b.map t,fun zero => ?_,?_⟩
  · have eq := congrArg (fun p : Polynomial A => p.coeff m) zero
    rw [coeff_map,coeff_zero] at eq
    exact one_ne_zero (((congrArg t lead).trans (map_one t)).symm.trans eq)
  rw [aeval_def,eval₂_map,comp,← hom_eval₂]
  have val : b.eval₂ (inside W j) x = 0 := by
    apply W.subtype_injective
    rw [map_zero,hom_eval₂,show W.subtype.comp (inside W j) =
      j.comp D.toSubring.subtype from rfl,← eval₂_map,map_toSubring]
    rw [eval₂_mul,eval₂_C,← aeval_def,show aeval (W.subtype x) P = 0 from minpoly.aeval k x.val,mul_zero]
  rw [val,map_zero]

theorem gauss_algebraic [Algebra.IsAlgebraic (Base k x) N] (g : Gauss V W (pt x)) :
    let _ := g.above.embed.toAlgebra
    Algebra.IsAlgebraic (fixedField (ResidueField V) (atResidue g.vars)) (ResidueField W) := by
  intro _
  apply residue_algebraic (k := Base k x)
  rintro z ⟨a,h⟩
  have m : z.val ∈ Base k x := h ▸ a.2
  exact ⟨⟨_,g.residual z.2 m⟩,rfl⟩

theorem cusp_residue [IsAlgClosed k] [Algebra.IsAlgebraic (Base k x) N] (c : constants k W)
    (sm : W.valuation x < 1) : Surjective c.map := by
  let _ := c.map.toAlgebra
  have : Algebra.IsAlgebraic k (ResidueField W) := by
    apply residue_algebraic (k := Base k x)
    rintro z ⟨a,h⟩
    exact c.rational_residue sm (show z.val ∈ Base k x from h ▸ a.2) z.2
  exact (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := ResidueField W)).2

end CatLib.Frobenius.External.Companion.Specialization.Mixed.Line
