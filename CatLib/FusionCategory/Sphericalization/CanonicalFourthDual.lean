/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 15:26:41 +08:00
-/
module

public import CatLib.TensorCategory.Sphericalization.FourthDual
public import CatLib.TensorCategory.Pivotal.PairMultiplicity
public import CatLib.TensorCategory.Basic

/-! # A canonical fourth-dual comparison for fusion categories (EGNO §§7.19–21)

Write `F` for the double dual with the evaluation convention of EGNO's
postfix star. We express the comparison as `g : 𝟭 C ≅ F ⋙ F`. Transporting
an arrow `f : F X ⟶ X` to a map into the double dual gives `g_X ≫ (F).map f`.
This avoids choosing an identification of the two opposite dual functors.

The comparison is constructed using balanced lifts on simple representatives.
The trace equation characterizes its components, so it is independent of
every such choice. This proof does not use a distinguished invertible object.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter

open CategoryTheory Limits MonoidalCategory
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
local notation "L" => SimpleClass C
local notation "F" => doubleDual C

include k in
/-- A simultaneous choice of balanced lifts, extended naturally by semisimplicity. -/
theorem exists_balanced_comparison :
    ∃ p : 𝟭 C ≅ F, ∀ i : L, Balanced (p.app i.rep) := by
  let := FiniteAbelianCategory.finite_simples (k := k) (C := C)
  let := Fintype.ofFinite L
  choose s hs using fun i : SimpleClass C => exists_balanced_simple k i.rep
  obtain ⟨p, e⟩ := exists_natIso_extending_simples k («F» := F) s
  refine ⟨p, fun i => ?_⟩
  rw [show p.app i.rep = s i from Iso.ext (e i)]
  exact hs i

/-- The comparison of the identity with the fourth dual. Its uniqueness is
proved below using only the traces on simple objects. -/
def canonicalFourthDual : 𝟭 C ≅ F ⋙ F :=
  SphericalCover.fourthSquare (exists_balanced_comparison (C := C) k).choose

local notation "g" => canonicalFourthDual (C := C) k

/-- Compatibility with the tensor comparison on the composite double dual. -/
theorem canonicalFourthDual_tensor : FourthDualTensorCompatible g :=
  fourthSquare_tensorCompatible_of_balanced_simples k _
    (exists_balanced_comparison (C := C) k).choose_spec

include k in
private theorem balanced_endomorphism {X : C} [Simple X] (t : X ≅ (F).obj X)
    (ht : Balanced t) (f : X ⟶ X) :
    leftQuantumTrace (f ≫ t.hom) =
      leftQuantumTrace (rightAdjointMate f ≫ rightAdjointMate t.inv) := by
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k f
  have sm : rightAdjointMate (c • 𝟙 X) = c • rightAdjointMate (𝟙 X) := by simp [rightAdjointMate]
  rw [← hc, sm, Linear.smul_comp, Linear.smul_comp, rightAdjointMate_id, Category.id_comp,
    Category.id_comp]
  apply (TensorCategory.unitEndEquiv (k := k) (C := C)).symm.injective
  change quantumDimensionLinear k X (c • t.hom) =
    quantumDimensionLinear k (Xᘁ : C) (c • rightAdjointMate t.inv)
  rw [map_smul, map_smul]
  exact congrArg (c • ·) (congrArg (TensorCategory.unitEndEquiv (k := k) (C := C)).symm ht)

/-- On a simple, every balanced lift gives the same component of the fourth dual. -/
theorem canonicalFourthDual_app {X : C} [Simple X] (t : X ≅ (F).obj X) (ht : Balanced t) :
    (g).hom.app X = t.hom ≫ (F).map t.hom := by
  let p := (exists_balanced_comparison (C := C) k).choose
  have h := (exists_balanced_comparison (C := C) k).choose_spec
  rw [canonicalFourthDual, SphericalCover.fourthSquare_hom]
  exact (balanced_lift_square k p (fun i =>
    congrArg (TensorCategory.unitEndEquiv (k := k) (C := C)).symm (h i))
    t (balanced_endomorphism k t ht)).symm

/-- Compatibility with the tensor unit. -/
theorem canonicalFourthDual_unit :
    (g).hom.app (𝟙_ C) = doubleDualUnit.hom ≫ (F).map doubleDualUnit.hom := by
  let : Simple (𝟙_ C) := FusionCategory.simpleUnit k
  let e := (unitRightDual (C := C)).symm
  have bal : Balanced (selfDualLift e) :=
    (TensorCategory.unitEndEquiv (k := k) (C := C)).symm.injective
      (quantumDimension_conjugate k e _ _ (selfDualLift_dual e))
  exact canonicalFourthDual_app k _ bal

/-- Independence of the natural extension, signs, and other choices on the simples. -/
theorem canonicalFourthDual_eq_square (p : 𝟭 C ≅ F) (h : ∀ i : L, Balanced (p.app i.rep)) :
    g = SphericalCover.fourthSquare p := by
  apply Iso.ext
  ext X
  apply hom_ext_from_simple k
  intro i a
  rw [show a ≫ (g).hom.app X = _ from (g).hom.naturality a,
    show a ≫ (SphericalCover.fourthSquare p).hom.app X = _ from
      (SphericalCover.fourthSquare p).hom.naturality a,
    canonicalFourthDual_app k (X := i.rep) _ (h i), SphericalCover.fourthSquare_hom]
  rfl

private theorem trace_mate_simple (i : L) (f : (F).obj i.rep ⟶ i.rep) :
    leftQuantumTrace (rightAdjointMate f) =
      leftQuantumTrace ((g).hom.app i.rep ≫ (F).map f) := by
  let p := (exists_balanced_comparison (C := C) k).choose
  let t : i.rep ≅ (F).obj i.rep := p.app i.rep
  have ht : Balanced t := (exists_balanced_comparison (C := C) k).choose_spec i
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k (t.hom ≫ f)
  have e : f = c • t.inv := by
    simpa [Linear.comp_smul] using (t.inv ≫= hc).symm
  have sm : rightAdjointMate (c • t.inv) = c • rightAdjointMate t.inv := by
    simp [rightAdjointMate]
  rw [e, sm, canonicalFourthDual_app k t ht, Functor.map_smul, Linear.comp_smul,
    Category.assoc, ← Functor.map_comp, t.hom_inv_id, (F).map_id, Category.comp_id]
  apply (TensorCategory.unitEndEquiv (k := k) (C := C)).symm.injective
  change quantumDimensionLinear k (i.repᘁ : C) (c • rightAdjointMate t.inv) =
    quantumDimensionLinear k i.rep (c • t.hom)
  rw [map_smul, map_smul]
  exact congrArg (c • ·) (congrArg (TensorCategory.unitEndEquiv (k := k) (C := C)).symm ht.symm)

/-- EGNO 7.21.8 in fourth-dual coordinates. The equation is linear in
`f` and holds on every object, without a simplicity or isomorphism hypothesis. -/
theorem canonicalFourthDual_trace {X : C} (f : (F).obj X ⟶ X) :
    leftQuantumTrace (rightAdjointMate f) =
      leftQuantumTrace ((g).hom.app X ≫ (F).map f) := by
  obtain ⟨n, J, ⟨e⟩⟩ := exists_rep_decomposition k X
  let V (i : Fin n) := (J i).rep
  let a (i : Fin n) := biproduct.ι V i ≫ e.inv
  let b (i : Fin n) := f ≫ e.hom ≫ biproduct.π V i
  have total : ∑ i, b i ≫ a i = f := by
    simp only [a, b, Category.assoc, ← Preadditive.comp_sum]
    simp_rw [← Category.assoc (biproduct.π V _)]
    rw [← Preadditive.sum_comp, biproduct.total, Category.id_comp, e.hom_inv_id, Category.comp_id]
  have part (i : Fin n) :
      leftQuantumTrace (rightAdjointMate (b i ≫ a i)) =
        leftQuantumTrace ((g).hom.app X ≫ (F).map (b i ≫ a i)) := by
    rw [comp_rightAdjointMate, leftQuantumTrace_cyclic, Functor.map_comp,
      ← Category.assoc, ← leftQuantumTrace_cyclic (a i)]
    have nat : a i ≫ (g).hom.app X = (g).hom.app (V i) ≫ (F).map ((F).map (a i)) :=
      (g).hom.naturality (a i)
    rw [← Category.assoc, nat, Category.assoc, ← Functor.map_comp]
    simpa only [comp_rightAdjointMate, doubleDual] using trace_mate_simple k (J i) ((F).map (a i) ≫ b i)
  apply (TensorCategory.unitEndEquiv (k := k) (C := C)).symm.injective
  change quantumDimensionLinear k (Xᘁ : C) (rightAdjointMate f) =
    quantumDimensionLinear k X ((g).hom.app X ≫ (F).map f)
  rw [← total, rightMate_sum, Functor.map_sum, Preadditive.comp_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (TensorCategory.unitEndEquiv (k := k) (C := C)).symm (part i)

/-- The comparison turns the trace of the inverse of any double-dual
identification into the complementary factor of its squared norm. -/
theorem canonicalFourthDual_trace_product {X : C} (φ : X ≅ (F).obj X) :
    quantumDimension k φ.hom * quantumDimension k ((g).hom.app X ≫ (F).map φ.inv) =
      squaredNormOfIso k φ := by
  simp only [squaredNormOfIso_eq]
  unfold quantumDimension
  rw [← canonicalFourthDual_trace k]

/-- EGNO 7.21.7 in fourth-dual coordinates. On a simple object, the product
of traces for just one identification already determines the component. -/
theorem canonicalFourthDual_app_iff {X : C} [Simple X] (φ : X ≅ (F).obj X)
    (u : X ≅ (F).obj ((F).obj X)) :
    u.hom = (g).hom.app X ↔
      quantumDimension k φ.hom * quantumDimension k (u.hom ≫ (F).map φ.inv) =
        squaredNormOfIso k φ := by
  refine ⟨fun h => by rw [h, canonicalFourthDual_trace_product], fun h => ?_⟩
  let t : X ≅ (F).obj X := (g).app X ≪≫ (F).mapIso φ.symm
  let v := u ≪≫ (F).mapIso φ.symm
  have eq : quantumDimension k v.hom = quantumDimension k t.hom :=
    mul_left_cancel₀ (simple_quantumDimension_ne_zero k φ)
      (h.trans (canonicalFourthDual_trace_product k φ).symm)
  obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k (v.hom ≫ t.inv)
  have hv : c • t.hom = v.hom := by simpa [Linear.smul_comp] using hc =≫ t.hom
  have one : c = 1 := by
    apply mul_right_cancel₀ (simple_quantumDimension_ne_zero k t)
    rw [one_mul]
    exact (map_smul (quantumDimensionLinear k X) c t.hom).symm.trans
      ((congrArg (quantumDimensionLinear k X) hv).trans eq)
  apply (cancel_mono ((F).map φ.inv)).mp
  change v.hom = t.hom
  simpa only [one, one_smul] using hv.symm

/-- The corrected order in EGNO 7.21.8, with `V = F X`. Thus
`δ_V⁻¹` has source `X` and target `F² X` and is applied after `f`. -/
theorem canonicalFourthDual_trace_mate {X : C} (f : (F).obj X ⟶ X) :
    leftQuantumTrace (rightAdjointMate f) = leftQuantumTrace (f ≫ (g).hom.app X) := by
  rw [leftQuantumTrace_cyclic f]
  exact canonicalFourthDual_trace k f

/-- The two dimensions of each normalized lift in the canonical
pivotalization agree, with no restriction on the characteristic. -/
theorem canonicalFourthDual_lift_balanced (A : SphericalCover g) :
    Balanced A.lift.1 := by
  have square : A.lift.1.hom ≫ (F).map A.lift.1.hom = (g).hom.app A.obj := A.lift.2
  unfold Balanced
  rw [canonicalFourthDual_trace k A.lift.1.inv, ← square, Category.assoc, ← Functor.map_comp,
    Iso.hom_inv_id, (F).map_id, Category.comp_id]

end CatLib.FusionCenter
