/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 13:10:22 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TwoSidedProduct
public import CatLib.FusionCategory.Frobenius.InductionComponent
public import CatLib.FusionCategory.Frobenius.LocalChainTransport
public import CatLib.FusionCategory.Dimension.CategoricalAmbient
public import CatLib.FusionCategory.Dimension.IntrinsicEquivalence

/-! # Double cosets as components of the regular bimodule -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.TwoSided
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
open FusionCenter DeligneTensorProduct InternalHochschild Local
open scoped Classical CatLib.SerreSubcategory MonoidalLeftAction
attribute [local instance] Abelian.hasFiniteBiproducts FusionCategory.reverseTensor fusionProductCategory
  ClosedSimpleClasses.fusionCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 90000
set_option synthInstance.maxSize 4096

variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C]
local notation "Q" => FusionProduct ℂ C Cᴹᵒᵖ
local notation "T" => ofFusion ℂ C Cᴹᵒᵖ
local notation "I" => SimpleClass C
local notation "ss" => (IsMultifusionCategory.semisimple (C := C) (k := ℂ))

open scoped CatLib.Frobenius.TwoSided
variable (D E : ClosedSimpleClasses ℂ C)

theorem pair_supported {U V : C} (a : D.property U) (b : E.property V) :
    (product D E).property (pair U V) := by
  intro l ne
  obtain ⟨⟨i,j⟩,rfl⟩ := (labels C).surjective l
  have h := (Module.finrank_pos_iff_exists_ne_zero (R := ℂ)).mpr ne
  rw [(Linear.homCongr ℂ (labelIso i j) (Iso.refl _)).finrank_eq,
      ← (deligneHom ℂ T i.rep j.rep U V).finrank_eq,Module.finrank_tensorProduct] at h
  exact (pair_mem D E i j).mpr ⟨a _ (Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_mul_pos_right h)),
    b _ (Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_mul_pos_left h))⟩

theorem orbit_iff [Fintype I] (X : C) (i : I) :
    InComponent (product D E) X i.rep ↔ i ∈ doubleCoset D E X := by
  rw [mem_doubleCoset]
  constructor
  · rintro ⟨Z,hZ,⟨r⟩⟩
    let G := actionRight Q X
    let : G.Additive := Functor.additive_of_preserves_binary_products _
    have pos : 0 < Module.finrank ℂ (i.rep ⟶ G.obj Z) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr ⟨r.i,fun h => id_nonzero _ (by simpa [h] using r.retract.symm)⟩
    obtain ⟨n,w,⟨e⟩⟩ := (IsMultifusionCategory.semisimple (k := ℂ) Z).exists_rep_decomposition
    let V := fun j => (w j).rep
    let e' := G.mapIso e ≪≫ G.mapBiproduct V
    rw [((Linear.homCongr ℂ (Iso.refl i.rep) e').trans
      (homBiproductLinearEquiv ℂ i.rep (G.obj ∘ V))).finrank_eq,Module.finrank_pi_fintype] at pos
    obtain ⟨j,_,hj⟩ := (Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp pos
    have hw := (product D E).property.prop_of_mono (biproduct.ι V j ≫ e.inv) hZ
    change 0 < Module.finrank ℂ (i.rep ⟶ G.obj (w j).rep) at hj
    have hm := ((product D E).simple_rep (w j)).mp hw
    obtain ⟨⟨a,b⟩,eq⟩ := (labels C).surjective (w j)
    rw [← eq] at hm hj
    obtain ⟨ha,hb⟩ := (pair_mem D E a b).mp hm
    obtain ⟨f,hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hj
    let := mono_of_nonzero_from_simple hf
    let t := LocalChain.retractMono f
    exact ⟨_,_,(D.simple_rep a).mpr ha,(E.simple_rep b).mpr hb,
      ⟨t.trans (.ofIso (G.mapIso (labelIso a b) ≪≫ act _ _ _))⟩⟩
  rintro ⟨U,V,a,b,⟨r⟩⟩
  exact ⟨_,pair_supported D E a b,⟨r.trans (.ofIso (act U V X).symm)⟩⟩

open BlockMorita LocalBlock
attribute [local instance] blockFusion diagonalPreadditive

local notation "allC" => (⊤ : ClosedSimpleClasses ℂ C)

theorem product_top (C : Type 1) [Category.{0} C] [FusionCategory ℂ C] :
    product (⊤ : ClosedSimpleClasses ℂ C) ⊤ = ⊤ := by
  apply top_unique
  intro i _
  obtain ⟨⟨a,b⟩,rfl⟩ := (labels C).surjective i
  exact (pair_mem _ _ a b).mpr ⟨trivial,trivial⟩

variable {A : Type 1} [Category.{0} A] [MultifusionCategory ℂ A]
    {U V : A} [Simple U] [Simple V] {u : Retract U (𝟙_ A)} {v : Retract V (𝟙_ A)}

theorem total {R M : Type 1} [Category.{0} R] [FusionCategory ℂ R] [Fintype (SimpleClass R)]
    [Category.{0} M] [Abelian M] [Linear ℂ M] [FiniteAbelianCategory ℂ M]
    [MonoidalLeftAction R M] [Fintype (SimpleClass M)] (L : ModuleLink R M u v)
    (J : M) [Simple J] :
    (∑ i : SimpleClass M, L.squaredNorm i.rep) = (⊤ : ClosedSimpleClasses ℂ R).categoricalDim := by
  let := L.baseLinear
  let := L.baseMonoidal
  let := LocalBlock.finite u v
  let := SimpleClass.fintype ℂ (Block u v)
  let := SimpleClass.fintype ℂ (Block u u)
  let := L.image_simple J
  let r := SimpleClass.repOfIso (L.image J)
  let t (i : SimpleClass (Block u v)) :=
    (semisimple_iso_doubleDual ℂ (IsMultifusionCategory.semisimple (k := ℂ)) i.rep.obj).some
  rw [ClosedSimpleClasses.categoricalDim_top (simpleDoubleDualIso ℂ),
    categoricalDimOfIso_equivalence ℂ _ (simpleDoubleDualIso ℂ) L.base,diagonal_dimension,
    (dimension_eq u v (SimpleClass.of (L.image J)) (block_of_retract u v (.ofIso r) (L.image_block J))).1,
    dimension_sum u v t]
  refine Fintype.sum_equiv (SimpleClass.equivOfEquivalence L.objects) _ _ fun i => ?_
  let e : ((SimpleClass.equivOfEquivalence L.objects) i).rep.obj ≅ L.image i.rep := (block u v).ι.mapIso (SimpleClass.mapRepIso L.objects.functor i)
  let := simple_underlying u v ((SimpleClass.equivOfEquivalence L.objects) i).rep
  exact (norm_iso u v e (t _) _).symm

variable (L : ModuleLink (FusionProduct ℂ C Cᴹᵒᵖ) C u v)

theorem action_norm {Z : Q} {J K : C} [Simple Z] [Simple J] [Simple K]
    (e : K ≅ (actionRight Q J).obj Z) (a : Z ≅ (doubleDual Q).obj Z) :
    L.squaredNorm K = squaredNormOfIso ℂ a * L.squaredNorm J := by
  let := L.image_simple J
  let := L.image_simple K
  let := L.baseLinear
  let := L.baseMonoidal
  let : L.base.functor.Additive := Functor.additive_of_preserves_binary_products _
  let X := L.base.functor.obj Z
  let := simple_obj L.base.functor Z
  let := simple_underlying u u X
  let t := (semisimple_iso_doubleDual ℂ (IsMultifusionCategory.semisimple (k := ℂ)) X).some
  let r : L.image K ≅ X.obj ⊗ L.image J :=
    (block u v).ι.mapIso (L.objects.functor.mapIso e ≪≫ L.action Z J)
  have h : squared u u X.obj = squaredNormOfIso ℂ a :=
    (diagonal_norm X t _).symm.trans (squaredNormOfIso_map ℂ L.base.functor a t)
  exact (squared_product u u v X.property (L.image_block J) r).trans (congrArg (· * _) h)

variable [Fintype (SimpleClass C)]

theorem translate_norm (i : I) :
    L.squaredNorm i.rep = squaredNormOfIso ℂ (simpleDoubleDualIso ℂ i) * L.squaredNorm (𝟙_ C) := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
  let F := leftFactor ℂ C Cᴹᵒᵖ
  let := FusionImage.simple ℂ F (leftFullyFaithful ℂ C Cᴹᵒᵖ) i.rep
  let t := (semisimple_iso_doubleDual ℂ (IsMultifusionCategory.semisimple (k := ℂ)) (F.obj i.rep)).some
  let e : pair i.rep (𝟙_ C) ≅ F.obj i.rep := (ofFusionExteriorIso ℂ C Cᴹᵒᵖ).app (i.rep,𝟙_ _)
  let r := (act i.rep (𝟙_ C) (𝟙_ C) ≪≫ ρ_ _ ≪≫ ρ_ _).symm ≪≫ (actionRight Q (𝟙_ C)).mapIso e
  rw [action_norm L r t,squaredNormOfIso_map ℂ F (simpleDoubleDualIso ℂ i)]

theorem nonzero (D : ClosedSimpleClasses ℂ C) : D.categoricalDim ≠ 0 := by
  let := SimpleClass.fintype ℂ D.Category
  rw [D.categoricalDim_eq_intrinsic (simpleDoubleDualIso ℂ)]
  exact categoricalDimOfIso_ne_zero ℂ _

theorem unit_norm : L.squaredNorm (𝟙_ C) = (allC).categoricalDim := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit ℂ
  let := SimpleClass.fintype ℂ Q
  have h := total L (𝟙_ C)
  rw [← product_top C,product_dim] at h
  have all : Finset.univ.filter (allC).mem = Finset.univ := by ext; simp; trivial
  have eq : ∑ i : I, squaredNormOfIso ℂ (simpleDoubleDualIso ℂ i) = (allC).categoricalDim := by
    rw [← categoricalMass_subcategory, all]; rfl
  simp_rw [translate_norm L] at h
  rw [← Finset.sum_mul,eq] at h
  exact mul_left_cancel₀ (nonzero _) h

theorem component_norm (X : C) :
    L.componentMass (product D E) X = categoricalMass (doubleCoset D E X) * (allC).categoricalDim := by
  unfold ModuleLink.componentMass categoricalMass
  rw [Finset.sum_mul]
  simp_rw [orbit_iff D E,translate_norm L,unit_norm L]
  rw [← Finset.sum_filter]
  simp

end CatLib.Frobenius.TwoSided
