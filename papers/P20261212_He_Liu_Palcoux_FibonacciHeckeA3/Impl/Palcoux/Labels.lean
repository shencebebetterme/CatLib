/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Palcoux.Fourier
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Palcoux.Paired
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Palcoux.Bottom
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Palcoux.Assembly

/-! # The exceptional center has rank 29

The induction Gram, modular identities, and indicators recover all
twenty-nine pairs of normalized dimensions and twists. The ordering
agrees with Appendix B of the Morita classification.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification
open CategoryTheory MonoidalCategory FusionCenter Matrix
open scoped goldenRatio Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

namespace Palcoux

namespace Modal
variable {L : Type*} [Fintype L] (d : Modal L)

theorem labels (z : ℂ) (prim : IsPrimitiveRoot z 60) (emb : (φ : ℂ) = 1+z^12+z^48) :
    ∃ e : Fin 29 ≃ L, (∀ j, 60 * d.q (e j) = Modular.col 0 j) ∧
      (∀ j, d.t (e j) = z ^ twistExponent j) := by
  have pair (j : Fin 5) : d.freq z 6 j = d.freq z 7 j ∧ d.freq z 8 j = d.freq z 9 j ∧
      d.freq z 6 j + d.freq z 8 j = 1 := by
    refine d.pairs (z ^ (12 * j.val)) ?_
    rw [← pow_mul,show 12 * j.val * 5 = 60 * j.val by ring,pow_mul,prim.pow_eq_one,one_pow]
  obtain ⟨a,ha,ac,location⟩ := d.paired z prim pair
  obtain ⟨p,g,h,bot⟩ := d.bottom z prim emb d.last_count d.null d.imaginary_phases a ha ac
  refine d.assemble z prim ?_ (d.imaginary z prim) (location p) bot
  obtain ⟨a0,a1,a2,a3⟩ := d.primary_count
  obtain ⟨a6,a7,a8,a9⟩ := d.counts
  obtain ⟨b0,b1,b2,b3,b4,b5⟩ := d.empty_counts
  intro k
  fin_cases k <;> norm_num [a0,a1,a2,a3,d.y_count,d.imaginary_count,a6,a7,a8,a9,h,g,b0,b1,b2,b3,b4,b5]

end Modal
end Palcoux
end CatLib.MoritaClassification
