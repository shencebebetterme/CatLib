/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 17:53:31 +08:00
-/
module

public import CatLib.FusionCategory.Witt.ChargeInvariant
public import CatLib.FusionCategory.Center.PositiveTransport

/-! # Modular data of complementary braided embeddings

For a Witt product witness the simple objects are indexed by pairs. Fusion
multiplicities multiply on these pairs, and so do the unnormalized Hopf
matrices for positive ribbons. This formulation applies to the two canonical
embeddings into the center of a category of modules.
-/

@[expose] public section
noncomputable section
namespace CatLib.Witt.Product
open CategoryTheory MonoidalCategory BraidedCategory FusionCenter
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {X Y Z : Model ℂ} (w : Product X Y Z)
    [Fintype (SimpleClass X.C)] [Fintype (SimpleClass Y.C)]

local notation "I" => SimpleClass X.C
local notation "J" => SimpleClass Y.C
local notation "E" => Sigma.fst (simplePairs w)
local notation "F" => w.F
local notation "G" => w.G

/-- Expand the two tensor factors separately on the simple basis. -/
theorem pair_multiplicity (i : I) (j : J) (A : X.C) (B : Y.C) :
    Module.finrank ℂ ((E (i,j)).rep ⟶ w.F.obj A ⊗ w.G.obj B) =
      Module.finrank ℂ (i.rep ⟶ A) * Module.finrank ℂ (j.rep ⟶ B) := by
  let U := (E (i,j)).rep
  have simple (a : I) (b : J) :
      Module.finrank ℂ (U ⟶ w.F.obj a.rep ⊗ w.G.obj b.rep) = if i = a ∧ j = b then 1 else 0 := by
    rw [← (Linear.homCongr ℂ (Iso.refl U) (w.simplePairs.2 a b)).finrank_eq]
    simp only [U,simpleClass_hom_finrank,Equiv.apply_eq_iff_eq,Prod.mk.injEq]
  have second (a : I) :
      Module.finrank ℂ (U ⟶ w.F.obj a.rep ⊗ w.G.obj B) =
        if i = a then Module.finrank ℂ (j.rep ⟶ B) else 0 := by
    refine (hom_finrank_image ℂ (G ⋙ tensorLeft (w.F.obj a.rep)) U B).trans ?_
    dsimp only [Functor.comp_obj, tensorLeft]
    by_cases e : i = a <;> simp [simple,e]
  refine (hom_finrank_image ℂ (F ⋙ tensorRight (w.G.obj B)) U A).trans ?_
  dsimp only [Functor.comp_obj, tensorRight]
  simp [second]

/-- Products of the simple pairs have the product fusion rule. -/
theorem pair_fusion (i a x : I) (j b y : J) :
    fusionMultiplicity ℂ (E (i,j)).rep (E (a,b)).rep (E (x,y)).rep =
      fusionMultiplicity ℂ i.rep a.rep x.rep * fusionMultiplicity ℂ j.rep b.rep y.rep := by
  let e : (w.F.obj i.rep ⊗ w.G.obj j.rep) ⊗ (w.F.obj a.rep ⊗ w.G.obj b.rep) ≅
      (w.F.obj i.rep ⊗ w.F.obj a.rep) ⊗ (w.G.obj j.rep ⊗ w.G.obj b.rep) :=
    ⟨tensorμ _ _ _ _, tensorδ _ _ _ _, tensorμ_tensorδ .., tensorδ_tensorμ ..⟩
  let f := (w.simplePairs.2 i j ⊗ᵢ w.simplePairs.2 a b) ≪≫ e ≪≫
    (Functor.Monoidal.μIso F _ _ ⊗ᵢ Functor.Monoidal.μIso G _ _)
  exact (Linear.homCongr ℂ (Iso.refl _) f).finrank_eq.trans (w.pair_multiplicity x y _ _)

variable [Fintype (SimpleClass Z.C)]
    {r : RibbonStructure X.C} {s : RibbonStructure Y.C} {t : RibbonStructure Z.C}

/-- In the paired basis, the positive S-matrix is the Kronecker product
of the two positive S-matrices. -/
theorem pair_sMatrix (hr : PositiveRibbon r) (hs : PositiveRibbon s) (ht : PositiveRibbon t)
    (i a : I) (j b : J) :
    t.sMatrix ℂ (E (i,j)) (E (a,b)) = r.sMatrix ℂ i a * s.sMatrix ℂ j b := by
  have tw (l : I) (m : J) :
      twistScalar ℂ t (E (l,m)) = twistScalar ℂ r l * twistScalar ℂ s m :=
    w.twist_at_pair l m _ (w.simplePairs.2 l m) (hr.map_twist ht F w.ff l) (hs.map_twist ht G w.gg m)
  have dim (l : I) (m : J) :
      ribbonTrace ℂ t (E (l,m)).rep (𝟙 _) =
        ribbonTrace ℂ r l.rep (𝟙 _) * ribbonTrace ℂ s m.rep (𝟙 _) := by
    rw [ht.dimension_eq_fpDim, hr.dimension_eq_fpDim, hs.dimension_eq_fpDim,
      fusionFPDim_iso ℂ (w.simplePairs.2 l m), fusionFPDim_tensor, Complex.ofReal_mul,
      fusionFPDim_map ℂ F (fun U V => (Functor.Monoidal.μIso F U V).symm)
        (Functor.Monoidal.εIso F).symm,
      fusionFPDim_map ℂ G (fun U V => (Functor.Monoidal.μIso G U V).symm)
        (Functor.Monoidal.εIso G).symm]
  have nz (l : I) (m : J) : twistScalar ℂ t (E (l,m)) ≠ 0 := (Vafa.twistUnit ℂ t _).ne_zero
  apply mul_left_cancel₀ (mul_ne_zero (nz i j) (nz a b))
  rw [sMatrix_balancing_sum, ← Equiv.sum_comp E, Fintype.sum_prod_type, tw, tw]
  rw [show ((twistScalar ℂ r i * twistScalar ℂ s j) * (twistScalar ℂ r a * twistScalar ℂ s b)) * (r.sMatrix ℂ i a * s.sMatrix ℂ j b) =
        (twistScalar ℂ r i * twistScalar ℂ r a * r.sMatrix ℂ i a) *
          (twistScalar ℂ s j * twistScalar ℂ s b * s.sMatrix ℂ j b) by ring,
    sMatrix_balancing_sum, sMatrix_balancing_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [w.pair_fusion, Nat.cast_mul, tw, dim]
  ring

end CatLib.Witt.Product
