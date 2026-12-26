/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 18:52:54 +08:00
-/
module

public import CatLib.FusionCategory.Witt.ProductRibbon
public import CatLib.Modular.IntegerGaussSumOver
public import CatLib.Modular.ProjectiveCongruenceOver
import CatLib.QuantumTopology.BraidedProduct
import CatLib.TensorCategory.Ribbon.RibbonStructures
import CatLib.CategoryTheory.Semisimple.FiniteNaturalMaps

/-! # Ribbon statistics of a Witt product

Complementary embeddings determine the product on all simple objects.
Use the universal extension to obtain the Hom comparison and the direct
sum decompositions, then use the ribbon summation formula of R569.
-/

public section
namespace CatLib.Witt.Product
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical CategoryTheory.Prod
attribute [local instance] productBraiding
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
universe u

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X Y Z : Model k}
    (p : Product X Y Z) (r : RibbonStructure X.C) (s : RibbonStructure Y.C)
    (t : RibbonStructure Z.C)
local notation "extProd" => p.F.prod p.G ⋙ tensor Z.C

private theorem deligne : CatLib.TensorCategory.IsDeligneProduct k extProd :=
  QuantumTopology.pairDeligne k p.F p.G p.ff p.gg p.centralizer X.nd

omit [IsAlgClosed k] [CharZero k] in
private theorem prodBraided : CatLib.TensorCategory.IsProdBraided extProd :=
  QuantumTopology.pairProdBraided k p.F p.G fun V W =>
    (p.centralizer _).mp (p.G.obj_mem_essImage W) V

omit [IsAlgClosed k] [CharZero k] in
/-- Compatibility on the two embeddings implies the pair formula. -/
theorem twist_pair_of_map
    (hf : ∀ V, p.F.map (r.θ.hom.app V) = t.θ.hom.app (p.F.obj V))
    (hg : ∀ W, p.G.map (s.θ.hom.app W) = t.θ.hom.app (p.G.obj W))
    (V : X.C) (W : Y.C) :
    t.θ.hom.app (p.F.obj V ⊗ p.G.obj W) =
      p.F.map (r.θ.hom.app V) ⊗ₘ p.G.map (s.θ.hom.app W) := by
  have h := (p.centralizer _).mp (p.G.obj_mem_essImage W) V
  rw [hf, hg, t.tensor, show (doubleBraiding _ _).hom = 𝟙 _ from h, Category.id_comp]

variable (ht : ∀ V W, t.θ.hom.app (p.F.obj V ⊗ p.G.obj W) =
    p.F.map (r.θ.hom.app V) ⊗ₘ p.G.map (s.θ.hom.app W))

include ht in
/-- Equality on exterior pairs determines the entire ambient ribbon. -/
theorem eq_ribbon_of_pair : t = p.ribbon r s := by
  apply RibbonStructure.ext_twist
  apply Iso.ext
  apply Semisimple.additive_natTrans_ext (IsMultifusionCategory.semisimple (k := k)) (𝟭 Z.C) _
  intro l
  obtain ⟨⟨i,j⟩,rfl⟩ := p.simplePairs.1.surjective l
  let e := p.simplePairs.2 i j
  apply (cancel_mono e.hom).mp
  change t.θ.hom.app _ ≫ (𝟭 Z.C).map e.hom = (p.ribbon r s).θ.hom.app _ ≫ (𝟭 Z.C).map e.hom
  rw [← t.θ.hom.naturality, ← (p.ribbon r s).θ.hom.naturality, ht, ribbon_pair]

variable [Fintype (SimpleClass X.C)] [Fintype (SimpleClass Y.C)] [Fintype (SimpleClass Z.C)]

section
include ht

theorem sum_twist_dimension {M : Type*} [AddCommMonoid M] (f : k → k → M) :
    (∑ l : SimpleClass Z.C, f (twistScalar k t l) (ribbonSimpleDimensionOver k t l)) =
      ∑ i : SimpleClass X.C, ∑ j : SimpleClass Y.C,
        f (twistScalar k r i * twistScalar k s j)
          (ribbonSimpleDimensionOver k r i * ribbonSimpleDimensionOver k s j) :=
  QuantumTopology.sumDeligne (T := extProd) r s t p.deligne p.prodBraided ht f

theorem twistLevel_of_pair :
    ribbonTwistLevelOver k t = Nat.lcm (ribbonTwistLevelOver k r) (ribbonTwistLevelOver k s) :=
  QuantumTopology.levelDeligne (T := extProd) r s t p.deligne p.prodBraided ht

theorem integerGaussSumOver_of_pair (n : ℤ) :
    integerGaussSumOver k t n = integerGaussSumOver k r n * integerGaussSumOver k s n :=
  QuantumTopology.gaussDeligne (T := extProd) r s t p.deligne p.prodBraided ht n

theorem gaussSums_of_pair :
    positiveGaussSum k t = positiveGaussSum k r * positiveGaussSum k s ∧
      negativeGaussSum k t = negativeGaussSum k r * negativeGaussSum k s :=
  QuantumTopology.gaussSignsDeligne (T := extProd) r s t p.deligne p.prodBraided ht

end

theorem ribbon_twistLevel :
    ribbonTwistLevelOver k (p.ribbon r s) =
      Nat.lcm (ribbonTwistLevelOver k r) (ribbonTwistLevelOver k s) :=
  p.twistLevel_of_pair r s _ (p.ribbon_pair r s)

theorem ribbon_integerGaussSumOver (n : ℤ) :
    integerGaussSumOver k (p.ribbon r s) n =
      integerGaussSumOver k r n * integerGaussSumOver k s n :=
  p.integerGaussSumOver_of_pair r s _ (p.ribbon_pair r s) n

end CatLib.Witt.Product
