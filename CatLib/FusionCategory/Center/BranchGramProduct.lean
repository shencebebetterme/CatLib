/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 17:53:31 +08:00
-/
module

public import CatLib.FusionCategory.Witt.ChargeInvariant
public import CatLib.FusionCategory.Center.PositiveTransport
public import CatLib.FusionCategory.LocalModuleTrace
public import CatLib.TensorCategory.Ribbon.BraidedTrace

/-! # Modular data of complementary braided embeddings

For a Witt product witness the simple objects are indexed by pairs. Fusion
multiplicities multiply on these pairs, and so do the unnormalized Hopf
matrices for twist-preserving embeddings. This formulation applies to the two canonical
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

/-- Preservation of a simple twist suffices to transport its dimension. -/
theorem dimension_of_twist {A D : Type*} [Category* A] [Category* D]
    [BraidedFusionCategory ℂ A] [BraidedFusionCategory ℂ D]
    (a : RibbonStructure A) (b : RibbonStructure D)
    (H : A ⥤ D) [H.Braided] [H.Additive] [H.Linear ℂ] (i : SimpleClass A)
    (h : b.θ.hom.app (H.obj i.rep) = twistScalar ℂ a i • 𝟙 _) :
    ribbonTrace ℂ b (H.obj i.rep) (𝟙 _) = ribbonTrace ℂ a i.rep (𝟙 _) := by
  have e := a.trace_braided b H (𝟙 i.rep) (by
    erw [← twistScalar_smul_id ℂ a i,Functor.map_smul,H.map_id,h]
    rfl)
  erw [H.map_id,ribbonTrace_asHom,ribbonTrace_asHom,Functor.map_smul,H.map_id,
    Linear.smul_comp,Category.id_comp,Linear.comp_smul,Functor.Monoidal.ε_η] at e
  let : Simple (𝟙_ D) := FusionCategory.simpleUnit ℂ
  exact smul_left_injective ℂ (id_nonzero (𝟙_ D)) e

/-- On complementary factors, the Hopf matrix is a Kronecker product
whenever the two embeddings preserve the simple twists. -/
theorem pair_sMatrix_of_twists
    (hr : ∀ i : I, t.θ.hom.app (w.F.obj i.rep) = twistScalar ℂ r i • 𝟙 _)
    (hs : ∀ j : J, t.θ.hom.app (w.G.obj j.rep) = twistScalar ℂ s j • 𝟙 _)
    (i a : I) (j b : J) :
    t.sMatrix ℂ (E (i,j)) (E (a,b)) = r.sMatrix ℂ i a * s.sMatrix ℂ j b := by
  have tw (l : I) (m : J) :
      twistScalar ℂ t (E (l,m)) = twistScalar ℂ r l * twistScalar ℂ s m :=
    w.twist_at_pair l m _ (w.simplePairs.2 l m) (hr l) (hs m)
  have dim (l : I) (m : J) :
      ribbonTrace ℂ t (E (l,m)).rep (𝟙 _) =
        ribbonTrace ℂ r l.rep (𝟙 _) * ribbonTrace ℂ s m.rep (𝟙 _) := by
    rw [← dimension_of_twist r t F l (hr l),← dimension_of_twist s t G m (hs m)]
    simp only [ribbonTrace_id_eq_pivotalDimension,← pivotalDimension_tensor]
    exact congrArg (TensorCategory.unitEndEquiv (k := ℂ) (C := Z.C)).symm
      (pivotalDimension_iso t.toBraidingTwist.toPivotal (w.simplePairs.2 l m))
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

/-- In the paired basis, the positive S-matrix is the Kronecker product
of the two positive S-matrices. -/
theorem pair_sMatrix (hr : PositiveRibbon r) (hs : PositiveRibbon s) (ht : PositiveRibbon t)
    (i a : I) (j b : J) :
    t.sMatrix ℂ (E (i,j)) (E (a,b)) = r.sMatrix ℂ i a * s.sMatrix ℂ j b := by
  exact w.pair_sMatrix_of_twists (hr.map_twist ht F w.ff) (hs.map_twist ht G w.gg) i a j b

end CatLib.Witt.Product
