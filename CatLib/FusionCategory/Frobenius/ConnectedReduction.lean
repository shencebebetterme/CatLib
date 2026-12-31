/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 16:00:35 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PartialTraces
public import CatLib.FusionCategory.Frobenius.ComponentTraces

/-! # Connected reduction of a finite tame configuration cover -/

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
variable {N G : Type} [Field N] [Algebra ℂ N] [Group G]
    {V : ValuationSubring ℂ} {W : ValuationSubring N} {z y : Fin n → N}
    {ρ : G →* RingAut N} {m : ℕ} {a : Form n → Nˣ}
    {i : Choice (Form n)}

variable (T : Tame V W ρ z a m)
include T

namespace Tame
variable [Finite G] [Infinite (ResidueField V)]

theorem no_split (cof : Cofinal V) {u : G → N} {x : N}
    (b : Binary u) (h : Near ρ W u x 1) (g : G) : u g = u 1 := by
  let _ := Fintype.ofFinite G
  have := T.gal.algebraic
  apply b.constant (T.vertical.integral_separates T.gal T.ind T.gauss) _ g
  intro r m
  have bound : (∑ a, ρ a r * u a) ∈ bounded ρ W :=
    (bounded ρ W).sum_mem fun a _ => Subring.mul_mem _
      (bounded_stable a r (T.integral_bounded m)) (b.bounded a)
  exact T.gauss.closed T.gal T.ind bound (T.functions m (T.gauss.cofinal cof) b h)

/-- The prolongation of the vertical Gauss valuation is invariant under the entire
ordered deck group. The group is allowed to have order divisible by the residue
characteristic. -/
theorem stable (cof : Cofinal V) : Stable ρ W.toSubring := by
  have := T.gal.algebraic
  intro g x m
  by_contra q
  obtain ⟨u,y,b,e,v,h⟩ := separate (T.gauss.scales T.gal.constants) m g q
  exact zero_ne_one (v.symm.trans ((T.no_split cof b h g).trans e))

theorem preserves (cof : Cofinal V) (g : G) (x : N) :
    W.valuation (ρ g x) = W.valuation x := by
  have := T.gal.algebraic
  obtain ⟨r,t,e⟩ := T.gauss.scales T.gal.constants x
  have le (x y : N) (v : W.valuation x ≤ W.valuation y) :
      W.valuation (ρ g x) ≤ W.valuation (ρ g y) := by
    obtain ⟨b,rfl⟩ := (W.valuation_le_iff _ _).mp v
    exact (W.valuation_le_iff _ _).mpr ⟨⟨_,T.stable cof g _ b.2⟩,(map_mul _ _ _).symm⟩
  rw [e,← t g]
  exact le_antisymm (le _ _ e.le) (le _ _ e.ge)

end Tame

end Diagonal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
