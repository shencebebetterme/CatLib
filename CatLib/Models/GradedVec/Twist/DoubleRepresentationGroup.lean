/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 15:17:29 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.DoubleSimpleClasses
public import CatLib.Models.GradedVec.Twist.DoubleFusion
public import CatLib.FusionCategory.Grothendieck.TableRingEquiv
public import Mathlib.Data.Finsupp.ToDFinsupp

/-! # The representation group of the twisted double

For each conjugacy class `c`, choose `g ∈ c`. The summand indexed by `c`
is the free abelian group on projective irreducible classes of `C_G(g)`
with multiplier `θ_g`. The decomposition is additive, since tensor product
can mix conjugacy classes.

See Willerton, *The twisted Drinfeld double of a finite group via gerbes
and finite groupoids*, §3.3, Theorem 19.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwistedDouble
open CategoryTheory
open scoped Classical
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Fintype G]
    {ω : G → G → G → kˣ} (h : IsAssociatorCocycle ω) (n : IsNormalizedAssociator ω)

/-- Write a virtual representation of `D^ω(G)` as a direct sum of virtual
projective representations, one for each centralizer. -/
def representationGroup :
    GrothendieckRing (Rep h n) ≃ₗ[ℤ]
      Π₀ c : ConjClasses G, ProjectiveIrrepClass (centralizerMultiplier ω (classRep c)) →₀ ℤ := by
  let := SimpleClass.fintype k (Rep h n)
  let b := (simpleBasis k).reindex (simpleClassification h n).symm
  exact b.repr.trans (sigmaFinsuppLequivDFinsupp ℤ)

/-- The class of the simple with label `(c,π)` gives the single basis
vector `[π]` in the `c` summand and zero in every other summand. -/
theorem representationGroup_simple (i : SimpleLabel ω) :
    representationGroup h n (GrothendieckRing.of (simpleClassification h n i).rep) =
      DFinsupp.single i.1 (Finsupp.single i.2 1) := by
  let := SimpleClass.fintype k (Rep h n)
  let b := (simpleBasis k).reindex (simpleClassification h n).symm
  have e : b i = GrothendieckRing.of (simpleClassification h n i).rep := by
    rw [Module.Basis.reindex_apply, simpleBasis_apply]
    rfl
  rw [← e]
  change sigmaFinsuppEquivDFinsupp (b.repr (b i)) = _
  rw [b.repr_self, sigmaFinsuppEquivDFinsupp_single]

end CatLib.TwistedDouble
