/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:08:42 +08:00
-/
module

public import CatLib.FusionCategory.MugerDecomposition
public import CatLib.FusionCategory.Grothendieck.RulesEquiv

/-!
# Fusion multiplicities in Müger decomposition

The simple classes are pairs. The multiplicity of their product is the
product of the two multiplicities, by applying the Hom tensor equivalence
to the tensor products in the two factors.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace FusionTable
variable {I J I' J' : Type*}

/-- The rule of a pair of independent factors. -/
def product (N : I → I → I → ℕ) (M : J → J → J → ℕ) (x y z : I × J) :=
  N x.1 y.1 z.1 * M x.2 y.2 z.2

theorem Relabels.product {N : I → I → I → ℕ} {M : J → J → J → ℕ}
    {N' : I' → I' → I' → ℕ} {M' : J' → J' → J' → ℕ}
    (a : Relabels N N') (b : Relabels M M') :
    Relabels (product N M) (product N' M') := by
  obtain ⟨e,u⟩ := a
  obtain ⟨f,v⟩ := b
  exact ⟨e.prodCongr f,fun x y z => congrArg₂ _ (u _ _ _) (v _ _ _)⟩

end FusionTable

namespace ClosedSimpleClasses
attribute [local instance] Abelian.hasFiniteBiproducts fusionCategory
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type*} [Category* C] [BraidedFusionCategory k C]
    [Fintype (SimpleClass C)] (S : ClosedSimpleClasses k C) (nd : IsMugerNondegenerate S.Category)

theorem multiplication_rule
    (a b c : SimpleClass S.Category × SimpleClass S.centralizer.Category) :
    categoryRule k C (S.multiplicationEquiv nd a) (S.multiplicationEquiv nd b)
        (S.multiplicationEquiv nd c) =
      FusionTable.product (categoryRule k S.Category)
        (categoryRule k S.centralizer.Category) a b c := by
  let i := S.multiplicationRepIso nd c.1 c.2
  let j := (S.multiplicationRepIso nd a.1 a.2 ⊗ᵢ S.multiplicationRepIso nd b.1 b.2) ≪≫
    Functor.Monoidal.μIso S.multiplication (a.1.rep,a.2.rep) (b.1.rep,b.2.rep)
  obtain ⟨e,_⟩ := S.multiplication_homEquiv nd (FusionCategory.intrinsicDim_ne_zero k S.Category)
    c.1.rep (a.1.rep ⊗ b.1.rep) c.2.rep (a.2.rep ⊗ b.2.rep)
  exact (Linear.homCongr k i j).finrank_eq.trans
    (e.finrank_eq.symm.trans (Module.finrank_tensorProduct ..))

include nd in
theorem relabels_product :
    FusionTable.Relabels (categoryRule k C)
      (FusionTable.product (categoryRule k S.Category) (categoryRule k S.centralizer.Category)) :=
  FusionTable.Relabels.symm ⟨S.multiplicationEquiv nd,
    fun a b c => (S.multiplication_rule nd a b c).symm⟩

end ClosedSimpleClasses
end CatLib
