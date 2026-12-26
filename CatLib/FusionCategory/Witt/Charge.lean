/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:01:43 +08:00
-/
module

public import CatLib.FusionCategory.Witt.ProductGaussSums
public import CatLib.Modular.IntegralGaussIndex
public import CatLib.FusionCategory.Witt.Condensation
public import CatLib.Modular.PositiveTwist

/-! # Multiplicativity of central charge and comparison through centers

The two factors need only be given by complementary braided embeddings.
Positivity lets us recover their twists from the ambient braided category.
See Davydov, Müger, Nikshych and Ostrik, Lemmas 5.26 and 5.27.
-/

@[expose] public section
noncomputable section
namespace CatLib.Witt
open CategoryTheory MonoidalCategory Limits FusionCenter
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false

variable {X Y Z : Model ℂ}

namespace Product
variable (w : Product X Y Z) {t : RibbonStructure Z.C}

/-- The simple twist scalar at a tensor product of centralizing simple objects
is the product of the two twist scalars. -/
theorem twist_at_pair (i : SimpleClass X.C) (j : SimpleClass Y.C) (l : SimpleClass Z.C)
    (e : l.rep ≅ w.F.obj i.rep ⊗ w.G.obj j.rep) {a b : ℂ}
    (ha : t.θ.hom.app (w.F.obj i.rep) = a • 𝟙 _)
    (hb : t.θ.hom.app (w.G.obj j.rep) = b • 𝟙 _) :
    twistScalar ℂ t l = a * b := by
  have cm := (w.centralizer _).mp (w.G.obj_mem_essImage j.rep) i.rep
  exact twistScalar_of_iso t l e (scalarTwist_tensor t cm ha hb)

variable [Fintype (SimpleClass X.C)] [Fintype (SimpleClass Y.C)] [Fintype (SimpleClass Z.C)]

/-- The positive Gauss sum splits into the two sums of weighted twists. -/
theorem gaussSum_of_twists (ht : PositiveRibbon t)
    (a : SimpleClass X.C → ℂ) (b : SimpleClass Y.C → ℂ)
    (ha : ∀ i, t.θ.hom.app (w.F.obj i.rep) = a i • 𝟙 _)
    (hb : ∀ j, t.θ.hom.app (w.G.obj j.rep) = b j • 𝟙 _) :
    ribbonGaussSum t =
      (∑ i, a i * (fusionFPDim ℂ i.rep : ℂ)^2) * (∑ j, b j * (fusionFPDim ℂ j.rep : ℂ)^2) := by
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  apply w.sum_simples
  intro i j l e
  rw [w.twist_at_pair i j l e (ha i) (hb j),ht l,fusionFPDim_iso ℂ e,fusionFPDim_tensor,
      fusionFPDim_map ℂ w.F (fun U V => (Functor.Monoidal.μIso w.F U V).symm)
        (Functor.Monoidal.εIso w.F).symm,
      fusionFPDim_map ℂ w.G (fun U V => (Functor.Monoidal.μIso w.G U V).symm)
        (Functor.Monoidal.εIso w.G).symm, Complex.ofReal_mul]
  ring

variable {r : RibbonStructure X.C} {s : RibbonStructure Y.C}

omit [Fintype (SimpleClass X.C)] [Fintype (SimpleClass Y.C)] [Fintype (SimpleClass Z.C)] in
include w in
/-- The ambient positive ribbon is the product ribbon on all objects. -/
theorem positive_eq_ribbon (hr : PositiveRibbon r) (hs : PositiveRibbon s) (ht : PositiveRibbon t) :
    t = w.ribbon r s :=
  w.eq_ribbon_of_pair r s t (w.twist_pair_of_map r s t
    (hr.map_app ht w.F w.ff) (hs.map_app ht w.G w.gg))

include w in
theorem twistLevel_lcm (hr : PositiveRibbon r) (hs : PositiveRibbon s) (ht : PositiveRibbon t) :
    ribbonTwistLevel t = Nat.lcm (ribbonTwistLevel r) (ribbonTwistLevel s) := by
  rw [w.positive_eq_ribbon hr hs ht]
  exact w.ribbon_twistLevel r s

include w in
/-- All integer indices are allowed, even when a Gauss sum vanishes. -/
theorem integerGaussSum_mul (hr : PositiveRibbon r) (hs : PositiveRibbon s) (ht : PositiveRibbon t)
    (n : ℤ) : integerGaussSum t n = integerGaussSum r n * integerGaussSum s n := by
  rw [w.positive_eq_ribbon hr hs ht]
  exact w.ribbon_integerGaussSumOver r s n

include w in
theorem higherGaussSum_mul (hr : PositiveRibbon r) (hs : PositiveRibbon s) (ht : PositiveRibbon t)
    (n : ℕ) : higherGaussSum t n = higherGaussSum r n * higherGaussSum s n := by
  simpa only [integerGaussSum_natCast] using w.integerGaussSum_mul hr hs ht n

include w in
theorem higherCentralCharge_mul (hr : PositiveRibbon r) (hs : PositiveRibbon s)
    (ht : PositiveRibbon t) (n : ℤ) :
    higherCentralCharge t n = higherCentralCharge r n * higherCentralCharge s n := by
  unfold higherCentralCharge
  rw [w.integerGaussSum_mul hr hs ht, norm_mul, Complex.ofReal_mul, div_mul_div_comm]

include w in
/-- Positive Gauss sums multiply for a braided Deligne decomposition. -/
theorem gaussSum_mul (hr : PositiveRibbon r) (hs : PositiveRibbon s) (ht : PositiveRibbon t) :
    ribbonGaussSum t = ribbonGaussSum r * ribbonGaussSum s := by
  simpa only [integerGaussSum_one] using w.integerGaussSum_mul hr hs ht 1

include w in
/-- `ξ(C ⊠ D) = ξ(C) ξ(D)` for the canonical positive ribbon structures. -/
theorem charge_mul (hr : PositiveRibbon r) (hs : PositiveRibbon s) (ht : PositiveRibbon t) :
    multiplicativeCentralCharge t = multiplicativeCentralCharge r * multiplicativeCentralCharge s := by
  unfold multiplicativeCentralCharge
  rw [w.gaussSum_mul hr hs ht,norm_mul,Complex.ofReal_mul,div_mul_div_comm]

end Product

section Comparison
variable [Fintype (SimpleClass X.C)] [Fintype (SimpleClass Y.C)] [Fintype (SimpleClass Z.C)]
    {r : RibbonStructure X.C} {s : RibbonStructure Y.C} {t : RibbonStructure Z.C}

/-- The opposite factor contributes the complex conjugate for every index. -/
theorem integerGaussSum_mul_conj (w : Product X Y.reverse Z)
    (hr : PositiveRibbon r) (hs : PositiveRibbon s) (ht : PositiveRibbon t) (n : ℤ) :
    integerGaussSum t n = integerGaussSum r n * conj (integerGaussSum s n) := by
  rw [w.integerGaussSum_mul hr (s := s.reverse) hs.reverse ht n, ← integerGaussSum_neg]
  exact congrArg (integerGaussSum r n * ·) (reverseRibbon_integerGaussSumOver ℂ s n)

theorem higherCentralCharge_mul_conj (w : Product X Y.reverse Z)
    (hr : PositiveRibbon r) (hs : PositiveRibbon s) (ht : PositiveRibbon t) (n : ℤ) :
    higherCentralCharge t n = higherCentralCharge r n * conj (higherCentralCharge s n) := by
  unfold higherCentralCharge
  rw [integerGaussSum_mul_conj w hr hs ht, norm_mul, Complex.norm_conj, Complex.ofReal_mul,
    map_div₀, Complex.conj_ofReal, div_mul_div_comm]

/-- A decomposition `Z ≃ X ⊠ Yʳᵉᵛ` gives the conjugate Gauss sum on the second factor. -/
theorem gaussSum_mul_conj (w : Product X Y.reverse Z)
    (hr : PositiveRibbon r) (hs : PositiveRibbon s) (ht : PositiveRibbon t) :
    ribbonGaussSum t = ribbonGaussSum r * conj (ribbonGaussSum s) := by
  simpa only [integerGaussSum_one] using integerGaussSum_mul_conj w hr hs ht 1

/-- The central charge of `X ⊠ Yʳᵉᵛ` is the ratio of the two phases. -/
theorem charge_mul_conj (w : Product X Y.reverse Z)
    (hr : PositiveRibbon r) (hs : PositiveRibbon s) (ht : PositiveRibbon t) :
    multiplicativeCentralCharge t = multiplicativeCentralCharge r * conj (multiplicativeCentralCharge s) := by
  unfold multiplicativeCentralCharge
  rw [gaussSum_mul_conj w hr hs ht, norm_mul, Complex.norm_conj, Complex.ofReal_mul,
    map_div₀,Complex.conj_ofReal,div_mul_div_comm]

end Comparison
end CatLib.Witt
