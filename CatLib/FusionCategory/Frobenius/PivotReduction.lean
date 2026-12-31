/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 15:08:22 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ResidualCoordinates
public import CatLib.FusionCategory.Frobenius.PivotRatios

/-! # Preservation of Gauss valuations by the pivot ratios -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Arrangement

namespace Diagonal

open MvPolynomial Submodule

variable {n : ℕ} {k K R S : Type} [Field k] [Field K] [Algebra k K]
    [CommRing R] [CommRing S] {x : Fin n → K}

open Mixed IsLocalRing
variable {V : ValuationSubring k} {W : ValuationSubring K}
    {b : Fin (n+1) → Form n}

theorem Spanning.independent_ratios (s : Spanning b) (u : AlgebraicIndependent k x)
    (hn : (n:k) ≠ 0) : AlgebraicIndependent k (ratios b x) := by
  let F := fixedField k x
  let a (i) : F := ⟨_,IntermediateField.subset_adjoin k _ (mem_range_self i)⟩
  have h : AlgebraicIndependent k a := AlgebraicIndependent.of_comp F.val u
  have : Algebra.IsAlgebraic (fixedField k a) F := adjoin_generators (k := k) (a := x)
  have t := (s.independent h hn).map' (f := F.val) F.val.injective
  have e : F.val ∘ ratios b a = ratios b x := by
    funext i
    rw [Function.comp_apply,ratios,map_div₀]
    exact congrArg₂ (· / ·) (form_map F.val.toRingHom a _) (form_map F.val.toRingHom a _)
  rwa [e] at t

theorem form_unit (r : Gauss V W x) (hn : (n : ResidueField V) ≠ 0) (a : Form n) :
    W.valuation (form x a) = 1 := by
  let _ := r.above.embed.toAlgebra
  let v (i) : W := ⟨_,r.vars i⟩
  have e := detect ((r.above.gauss_iff r.vars).mp r) hn a
  have nz : residue W (form v a) ≠ 0 := by rw [form_map]; exact e
  have t := (W.valuation_eq_one_iff _).mp ((residue_ne_zero_iff_isUnit _).mp nz)
  rw [← show W.subtype (form v a) = form x a from form_map _ _ _]
  exact t

theorem Spanning.gauss (s : Spanning b) (r : Gauss V W x)
    (hn : (n : ResidueField V) ≠ 0) : Gauss V W (ratios b x) := by
  let _ := r.above.embed.toAlgebra
  let v (i) : W := ⟨_,r.vars i⟩
  have u := (r.above.gauss_iff r.vars).mp r
  have z (i) : ratios b x i ∈ W := by
    rw [← W.valuation_le_one_iff,ratios,map_div₀,form_unit r hn,form_unit r hn,div_one]
  apply (r.above.gauss_iff z).mpr
  have e : atResidue z = ratios b (atResidue r.vars) := by
    funext i
    apply (eq_div_iff (detect u hn _)).mpr
    let a : W := ⟨_,z i⟩
    have eq : a * form v (b i.succ) = form v (b i.castSucc) := by
      apply W.subtype_injective
      rw [map_mul,form_map,form_map]
      have nz := W.valuation.ne_zero_iff.mp ((form_unit r hn (b i.succ)).trans_ne one_ne_zero)
      exact div_mul_cancel₀ _ nz
    have t := congrArg (residue W) eq
    rw [map_mul,form_map,form_map] at t
    exact t
  rw [e]
  exact s.independent_ratios u hn

end Diagonal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
