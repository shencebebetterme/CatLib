/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 19:16:35 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LocalBlockDimensions
public import CatLib.FusionCategory.Frobenius.LocalBlockConjugation
public import CatLib.FusionCategory.Frobenius.LocalIndex
public import CatLib.CategoryTheory.Monoidal.Duality.Invertible
public import CatLib.CategoryTheory.Monoidal.InvertibleEquivalence
import all CatLib.FusionCategory.FibonacciAction

/-! # The endofunctor criterion for index two (Corollary 10.4) -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.LocalBlock
open CategoryTheory MonoidalCategory FusionCenter BlockMorita Limits
open scoped Classical MonoidalCategory MonoidalLeftAction CatLib.SerreSubcategory
attribute [local instance] Abelian.hasFiniteBiproducts blockFusion action Local.diagonalPreadditive
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

section
variable {C : Type*} [Category* C] [FusionCategory ℂ C]

/-- Order exactly two, with the nonidentity condition explicit. -/
def unitPlusInvolution (H : C) : Prop :=
  ∃ g : C, IsTensorInvertible g ∧ ¬ Nonempty (g ≅ 𝟙_ C) ∧
    Nonempty (g ⊗ g ≅ 𝟙_ C) ∧ Nonempty (H ≅ (𝟙_ C) ⊞ g)

/-- A connected self-dual object of dimension two has a self-dual
invertible complement to the tensor unit. -/
theorem connected_two {H : C} (sd : Hᘁ ≅ H)
    (conn : Module.finrank ℂ (𝟙_ C ⟶ H) = 1) :
    fusionFPDim ℂ H = 2 ↔ unitPlusInvolution H := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
  constructor
  · intro two
    obtain ⟨f,hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (by rw [conn]; decide :
      0 < Module.finrank ℂ (𝟙_ C ⟶ H))
    obtain ⟨g,⟨e⟩⟩ := split_simple_mono ℂ hf
    have dim := biprod_dimension ℂ e
    rw [two, fusionFPDim_unit] at dim
    have dg : fusionFPDim ℂ g = 1 := by linarith
    let : Simple g := simple_of_fusionFPDim_lt_two ℂ (by rw [dg]; norm_num) (by rw [dg]; norm_num)
    have invg : IsTensorInvertible g := by
      let a := SimpleClass.repOfIso g
      exact IsTensorInvertible.of_iso (tensorInvertible_of_fusionFPDim_sq ℂ (SimpleClass.of g)
        (by rw [fusionFPDim_iso ℂ a,dg,one_pow])) a
    have ne : ¬ Nonempty (g ≅ 𝟙_ C) := by
      rintro ⟨a⟩
      let r := e ≪≫ biprod.mapIso (Iso.refl _) a
      have eq := ((Linear.homCongr ℂ (Iso.refl (𝟙_ C)) r).trans
        (homToBiconeEquiv ℂ (BinaryBiproduct.bicone (𝟙_ C) (𝟙_ C)) biprod.total (𝟙_ C))).finrank_eq
      rw [Module.finrank_prod, conn, finrank_endomorphism_simple_eq_one] at eq
      omega
    let : Simple (gᘁ : C) := simple_rightDual ℂ g
    let p : H ⟶ g := e.hom ≫ biprod.snd
    let i : g ⟶ H := biprod.inr ≫ e.inv
    let j := rightAdjointMate p ≫ sd.hom
    have jn : j ≠ 0 := by
      intro z
      have iz : i ≫ p = 𝟙 g := by simp [i,p]
      apply id_nonzero (gᘁ : C)
      simpa [j, ← comp_rightAdjointMate, iz] using
        congrArg (fun t => t ≫ sd.inv ≫ rightAdjointMate i) z
    have a : j ≫ e.hom ≫ biprod.fst = 0 := by
      by_contra hn
      let := isIso_of_hom_simple hn
      let := RightRigidCategory.rightDual (𝟙_ C)
      exact ne ⟨(semisimple_iso_doubleDual ℂ (IsMultifusionCategory.semisimple (k := ℂ)) g).some ≪≫
        (dualIso (asIso (j ≫ e.hom ≫ biprod.fst))).symm ≪≫ unitRightDual⟩
    have b : j ≫ e.hom ≫ biprod.snd ≠ 0 := by
      intro z
      apply jn
      apply (cancel_mono e.hom).mp
      ext <;> simp [a,z]
    let := isIso_of_hom_simple b
    let := (invg.pairing_isIso (gᘁ : C)).1
    exact ⟨g,invg,ne,⟨whiskerRightIso (asIso (j ≫ e.hom ≫ biprod.snd)).symm g ≪≫
      asIso (ε_ g (gᘁ : C))⟩,⟨e⟩⟩
  · rintro ⟨g,_,_,⟨r⟩,⟨e⟩⟩
    have dim := fusionFPDim_iso ℂ r
    rw [fusionFPDim_tensor, fusionFPDim_unit] at dim
    rw [biprod_dimension ℂ e, fusionFPDim_unit]
    nlinarith [(Local.regular_vector C).nonneg (IsMultifusionCategory.semisimple (k := ℂ) g)]

end

variable {A : Type*} [Category* A] [MultifusionCategory ℂ A]
    {U V W : A} [Simple U] [Simple V] [Simple W]
    {u : Retract U (𝟙_ A)} {v : Retract V (𝟙_ A)} {w : Retract W (𝟙_ A)}

omit [Simple W] in
/-- Rotate the four factors of the internal end of XF. Neither the
product nor the two factors have to be simple. -/
theorem end_product (X : Block u v) (F : Block v w) (J : Block u w)
    (e : J.obj ≅ X.obj ⊗ F.obj) :
    fusionFPDim ℂ (homObj J J) =
      fusionFPDim ℂ (homObj X X) * fusionFPDim ℂ (homObj F F) := by
  let K := blockTensor v u (homObj F F) (opposite X)
  calc
    _ = fusionFPDim ℂ (blockTensor u u X K) := by
      apply fusionFPDim_iso ℂ
      apply (block u u).isoMk
      exact (tensorIso e ((dualIso e).symm ≪≫ rightDualTensorIso _ _)) ≪≫
        (α_ _ _ _) ≪≫ whiskerLeftIso _ (α_ _ _ _).symm
    _ = _ := by
      rw [Local.rectangular_fpDim, show homObj X X = blockTensor u u X (opposite X) from rfl, Local.rectangular_fpDim X (opposite X),
        mul_comm, ← fusionFPDim_tensor]
      exact fusionFPDim_iso ℂ ((block v v).isoMk (α_ _ _ _))

theorem end_two (F : Block v w) [Simple F] :
    fusionFPDim ℂ (homObj F F) = 2 ↔ unitPlusInvolution (homObj F F) := by
  let := linear v w
  exact connected_two (homObjDual F F) (Local.internalEnd_connected (internalHom F F))

omit [Simple W] in
theorem end_positive (F : Block v w) [Simple F] : 0 < fusionFPDim ℂ (homObj F F) := by
  let := linear v w
  have h := Local.internalEnd_connected (internalHom F F)
  obtain ⟨f,hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (show 0 < Module.finrank ℂ (𝟙_ (Block v v) ⟶ homObj F F) by rw [h]; decide)
  exact fusionFPDim_pos_of_nonzero ℂ _ fun z => hf (z.eq_of_tgt _ _)

omit [Simple W] in
theorem end_one (F : Block v w) [Simple F] :
    fusionFPDim ℂ (homObj F F) = 1 ↔ Nonempty (homObj F F ≅ 𝟙_ (Block v v)) := by
  let := linear v w
  let : Simple (𝟙_ (Block v v)) := FusionCategory.simpleUnit ℂ
  constructor
  · intro h
    let := simple_of_fusionFPDim_lt_two ℂ (end_positive F) (by rw [h]; norm_num)
    obtain ⟨f,hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
      (show 0 < Module.finrank ℂ (𝟙_ (Block v v) ⟶ homObj F F) by
        rw [Local.internalEnd_connected (internalHom F F)]; decide)
    let := isIso_of_hom_simple hf
    exact ⟨(asIso f).symm⟩
  · rintro ⟨e⟩
    rw [fusionFPDim_iso ℂ e, fusionFPDim_unit]

/-- Corollary 10.4 in the three corners. The two isomorphisms specify
the value of the functor on the generator and the induced generator's
internal end. No condition on FP dimensions is imposed on the functor. -/
theorem corollary10_4_linking [Fintype (SimpleClass (Block u u))]
    [Fintype (SimpleClass (Block u w))] [Nonempty (SimpleClass (Block u w))]
    (E : ClosedSimpleClasses ℂ (Block u u))
    (X : Block u v) (F : Block v w) (J : Block u w) [Simple X] [Simple F] [Simple J]
    (e : J.obj ≅ X.obj ⊗ F.obj)
    (a : homObj X X ≅ (E.supportedPart (homObj J J)).obj)
    (d : Block u w → ℝ) (hd : IsModuleFPDimension (C := Block u u) ℂ d)
    (nd : Local.mass d = fusionGlobalFPDim (C := Block u u) ℂ) :
    let := finite u w
    let := linear u w
    let q := Local.normalizedMass E (semisimple u w) d J
    q = fusionFPDim ℂ (homObj F F) ∧
      (q = 2 ↔ unitPlusInvolution (homObj F F)) ∧
      (E.property (homObj J J) ↔ Nonempty (homObj F F ≅ 𝟙_ (Block v v)) ∧
        Nonempty (homObj (opposite F) (opposite F) ≅ 𝟙_ (Block w w))) := by
  let := finite u w
  let := linear u w
  let := oppositeSimple F
  obtain ⟨r,s⟩ := Local.normalizedMass_formula E hd (Local.block_ind u w)
    (semisimple u w) nd J (internalHom J J)
  rw [← fusionFPDim_iso ℂ a, end_product X F J e, mul_div_cancel_left₀ _ (end_positive X).ne'] at r
  refine ⟨r, r ▸ end_two F, ?_⟩
  rw [← s, r, ← end_one, ← end_one, ← Local.end_symmetry, and_self]

end CatLib.Frobenius.LocalBlock
