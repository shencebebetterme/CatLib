/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 00:01:43 +08:00
-/
module

public import CatLib.FusionCategory.Witt.SimplePairs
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
  have ht : t.θ.hom.app (w.F.obj i.rep ⊗ w.G.obj j.rep) = (a * b) • 𝟙 _ := by
    rw [t.tensor, show (doubleBraiding _ _).hom = 𝟙 _ from cm, Category.id_comp,ha,hb]
    simp [MonoidalCategory.tensorHom_def,MonoidalLinear.smul_whiskerRight,MonoidalLinear.whiskerLeft_smul,
      Linear.comp_smul,mul_smul]
    exact smul_comm ..
  have nat := t.θ.hom.naturality e.hom
  change e.hom ≫ t.θ.hom.app _ = t.θ.hom.app l.rep ≫ e.hom at nat
  rw [ht, ← twistScalar_smul_id ℂ t l, Linear.smul_comp, Linear.comp_smul] at nat
  simp only [Functor.id_obj,Category.comp_id,Category.id_comp] at nat
  exact smul_left_injective ℂ (fun h => id_nonzero l.rep (by simpa [h] using e.hom_inv_id.symm)) nat.symm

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

include w in
/-- Positive Gauss sums multiply for a braided Deligne decomposition. -/
theorem gaussSum_mul (hr : PositiveRibbon r) (hs : PositiveRibbon s) (ht : PositiveRibbon t) :
    ribbonGaussSum t = ribbonGaussSum r * ribbonGaussSum s := by
  rw [w.gaussSum_of_twists ht _ _ (hr.map_twist ht w.F w.ff) (hs.map_twist ht w.G w.gg)]
  simp only [ribbonGaussSum,hr _,hs _]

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

/-- A decomposition `Z ≃ X ⊠ Yʳᵉᵛ` gives the conjugate Gauss sum on the second factor. -/
theorem gaussSum_mul_conj (w : Product X Y.reverse Z)
    (hr : PositiveRibbon r) (hs : PositiveRibbon s) (ht : PositiveRibbon t) :
    ribbonGaussSum t = ribbonGaussSum r * conj (ribbonGaussSum s) := by
  have ht' (j : SimpleClass Y.C) : t.θ.hom.app (w.G.obj j.rep) =
      (twistScalar ℂ s j)⁻¹ • 𝟙 _ := by
    have cl := hs.reverse_closure j
    exact ht.map_closed_crossing (C := Y.reverse.C) w.G w.gg j.rep (j.repᘁ : Y.C) cl
  rw [w.gaussSum_of_twists ht (twistScalar ℂ r) (fun j => (twistScalar ℂ s j)⁻¹)
    (hr.map_twist ht w.F w.ff) ht']
  unfold ribbonGaussSum
  rw [map_sum]
  simp only [map_mul,map_pow,hr _,hs _,Complex.conj_ofReal]
  simp_rw [Complex.inv_eq_conj (ribbonTwist_norm_one s _)]

/-- The central charge of `X ⊠ Yʳᵉᵛ` is the ratio of the two phases. -/
theorem charge_mul_conj (w : Product X Y.reverse Z)
    (hr : PositiveRibbon r) (hs : PositiveRibbon s) (ht : PositiveRibbon t) :
    multiplicativeCentralCharge t = multiplicativeCentralCharge r * conj (multiplicativeCentralCharge s) := by
  unfold multiplicativeCentralCharge
  rw [gaussSum_mul_conj w hr hs ht, norm_mul, Complex.norm_conj, Complex.ofReal_mul,
    map_div₀,Complex.conj_ofReal,div_mul_div_comm]

end Comparison
end CatLib.Witt
