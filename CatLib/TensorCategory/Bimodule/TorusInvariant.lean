/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, R1446.
-/
module

public import CatLib.TensorCategory.Bimodule.TorusMatrix
public import CatLib.TensorCategory.Bimodule.ExactModule
public import CatLib.TensorCategory.FusionMultiplicity
public import CatLib.Modular.Invariant.Basic

/-! # Modular invariance of the FRS torus partition function

The vacuum multiplicity counts endomorphisms of the regular bimodule.
With both crossings independent, this criterion holds before any
choice of normalization of the modular data.
-/

@[expose] public section
noncomputable section

namespace CatLib.TensorCategory
open CategoryTheory Limits MonoidalCategory MonObj ComonObj BraidedCategory
attribute [local instance] _root_.Bimod.bimodPreadditive _root_.Bimod.bimodLinear

variable (k : Type*) [Field k] {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  {A : C} [MonObj A]

/-- Inserting two units changes neither bimodule action. -/
theorem inductionMultiplicity_unit_unit (s t : Bool) :
    Bimod.inductionMultiplicity k s t (Mon.mk A) (𝟙_ C) (𝟙_ C) =
      Module.finrank k (Bimod.regular (Mon.mk A) ⟶ Bimod.regular (Mon.mk A)) := by
  rw [Bimod.inductionMultiplicity_eq_finrank_shift]
  let e : Bimod.shift (Bimod.crossing s (𝟙_ C)) (Bimod.crossing t (𝟙_ C))
      (Bimod.regular (Mon.mk A)) ≅ Bimod.regular (Mon.mk A) := by
    cases s <;> cases t
    all_goals refine Bimod.isoOfIso ((λ_ (A ⊗ 𝟙_ C)) ≪≫ ρ_ A) ?_ ?_
    all_goals
      dsimp [Bimod.crossing, Bimod.shift, Bimod.shiftLeft, Bimod.shiftRight, Bimod.regular,
        reverseBraiding, Center.ofBraidedObj, Iso.trans_hom]
      simp only [braiding_tensorUnit_left, braiding_inv_tensorUnit_left]
      monoidal
  exact (Linear.homCongr k e (Iso.refl (Bimod.regular (Mon.mk A)))).finrank_eq

omit [BraidedCategory C] in
/-- Over a multifusion category, an object in a category of bimodules
over separable algebras is simple iff its endomorphisms are scalars. -/
theorem Bimod.finrank_end_eq_one_iff [IsAlgClosed k] [AdmitsMultifusion k C]
    {R S : Mon C} (hR : IsSeparableAlgebraObject R.X) (hS : IsSeparableAlgebraObject S.X)
    (M : Bimod R S) : Module.finrank k (M ⟶ M) = 1 ↔ Simple M := by
  have := Bimod.isFiniteAbelian_of_isSeparableAlgebra (A := R) (B := S) k hR hS
  have := Bimod.isSemisimple_of_isSeparableAlgebra (A := R) (B := S) k hR hS
  refine ⟨simple_of_finrank_end_eq_one k _, fun h => ?_⟩
  let := AdmitsLocallyFinite.toAbelian k (Bimod R S)
  have := AdmitsLocallyFinite.finite_hom (k := k) M M
  exact finrank_endomorphism_simple_eq_one k M

omit [BraidedCategory C] [MonoidalLinear k C] in
include k in
/-- For separable bimodules one may test simplicity on subobjects of the
underlying object equipped with the two compatible actions. -/
theorem Bimod.simple_iff_carrier [AdmitsMultifusion k C] {R S : Mon C}
    (hR : IsSeparableAlgebraObject R.X) (hS : IsSeparableAlgebraObject S.X) (M : Bimod R S) :
    Simple M ↔ ¬ IsZero M.X ∧
      ∀ (N : Bimod R S) (f : N ⟶ M), Mono f.hom → f.hom ≠ 0 → IsIso f.hom := by
  constructor
  · intro h
    refine ⟨fun hz => id_nonzero M (Bimod.hom_ext _ _ ((IsZero.iff_id_eq_zero _).mp hz)),
      fun N f hm hn => ?_⟩
    have : Mono f := ⟨fun g g' eq => Bimod.hom_ext _ _
      ((cancel_mono f.hom).mp (congrArg Bimod.Hom.hom eq))⟩
    have : IsIso f := (Simple.mono_isIso_iff_nonzero f).mpr fun eq => hn (congrArg Bimod.Hom.hom eq)
    exact (Bimod.forget R (B := S)).map_isIso f
  · rintro ⟨hne, h⟩
    constructor
    intro N f hm
    refine ⟨fun hf he => hne ((IsZero.iff_id_eq_zero _).mpr ?_), fun hn => ?_⟩
    · have h1 : 𝟙 M = 0 := by
        exact (IsIso.inv_hom_id f).symm.trans ((congrArg (inv f ≫ ·) he).trans comp_zero)
      exact congrArg Bimod.Hom.hom h1
    · have := AdmitsMultifusion.toHasSimpleBiproducts k (C := C)
      obtain ⟨g, hg⟩ := Bimod.exists_comp_comp_eq hR hS
        (fun p => SemisimpleAbelian.exists_regular_of_isSemisimple k p) f
      have hfg : f ≫ g = 𝟙 _ := (cancel_mono f).mp (by rw [Category.assoc, hg, Category.id_comp])
      have hc : Mono f.hom := SplitMono.mono ⟨g.hom, congrArg Bimod.Hom.hom hfg⟩
      have : IsIso f.hom := h N f hc fun e => hn (Bimod.hom_ext _ _ e)
      exact (Bimod.isoOfIso (P := N) (Q := M) (asIso f.hom) f.left_act_hom
        f.right_act_hom).isIso_hom

variable {k} [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} [ComonObj A]

/-- Divide the coproduct by its specialness constant to split multiplication. -/
theorem IsSpecialSymmetricFrobenius.isSeparable (h : IsSpecialSymmetricFrobenius k θ A) :
    IsSeparableAlgebraObject A := by
  obtain ⟨d, hd, e⟩ := h.comul_mul
  refine ⟨d⁻¹ • Δ[A], ⟨?_, ?_⟩, ?_⟩
  · simp only [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, h.frobenius.1]
  · simp only [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul, h.frobenius.2]
  · rw [Linear.smul_comp, e, smul_smul, inv_mul_cancel₀ hd, one_smul]

variable [IsAlgClosed k]

/-- FRS vacuum formula, with the multiplicity in natural numbers. -/
theorem IsSpecialSymmetricFrobenius.vacuum (h : IsSpecialSymmetricFrobenius k θ A)
    [AdmitsMultifusion k C] {U : C} (e : U ≅ 𝟙_ C) :
    Bimod.inductionMultiplicity k true false (Mon.mk A) U U =
        Module.finrank k (Bimod.regular (Mon.mk A) ⟶ Bimod.regular (Mon.mk A)) ∧
      (Bimod.inductionMultiplicity k true false (Mon.mk A) U U = 1 ↔
        Simple (Bimod.regular (Mon.mk A))) := by
  rw [inductionMultiplicity_congr k e e, inductionMultiplicity_unit_unit]
  exact ⟨rfl, Bimod.finrank_end_eq_one_iff k h.isSeparable h.isSeparable _⟩

variable [Fintype (SimpleClass C)] [DecidableEq (SimpleClass C)]

/-- The torus matrix commutes with S and T after any scalar normalizations. -/
theorem IsSpecialSymmetricFrobenius.commute (h : IsSpecialSymmetricFrobenius k θ A)
    (hθ : IsModular k θ) (a b : k) :
    Commute (a • sMatrix k θ) (torusMatrix k A) ∧
      Commute (b • twistMatrix k θ) (torusMatrix k A) := by
  obtain ⟨S⟩ := exists_symmetricSeparability h.isRibbon A h
  constructor
  · show _ * _ = _ * _
    rw [Matrix.smul_mul, Matrix.mul_smul, hθ.sMatrix_mul_torusMatrix k S]
  · show _ * _ = _ * _
    rw [Matrix.smul_mul, Matrix.mul_smul, hθ.1.twistMatrix_mul_torusMatrix k S]

/-- Fuchs–Runkel–Schweigert modular invariance for a simple special symmetric
Frobenius algebra. The vacuum can be represented by any chosen simple unit. -/
theorem IsSpecialSymmetricFrobenius.isModularInvariant (h : IsSpecialSymmetricFrobenius k θ A)
    (hθ : IsModular k θ) (hs : Simple (Bimod.regular (Mon.mk A)))
    (i : SimpleClass C) (ei : i.rep ≅ 𝟙_ C) :
    IsModularInvariant i (sMatrix k θ) (fun j : SimpleClass C => twistScalar k θ j.rep)
      (torusMatrix k A) := by
  have := hθ.1.1
  obtain ⟨S⟩ := exists_symmetricSeparability h.isRibbon A h
  refine ⟨fun _ _ => ⟨_, rfl⟩, ?_, hθ.sMatrix_mul_torusMatrix k S,
    IsModularInvariant.diagonal_iff.mp (hθ.1.twistMatrix_mul_torusMatrix k S)⟩
  simp [torusMatrix, (h.vacuum ei).2.mpr hs]

/-- In characteristic zero the vacuum entry detects simplicity as well as
being forced by it. -/
theorem IsSpecialSymmetricFrobenius.isModularInvariant_iff [CharZero k]
    (h : IsSpecialSymmetricFrobenius k θ A) (hθ : IsModular k θ) (i : SimpleClass C)
    (ei : i.rep ≅ 𝟙_ C) :
    IsModularInvariant i (sMatrix k θ) (fun j : SimpleClass C => twistScalar k θ j.rep)
      (torusMatrix k A) ↔ Simple (Bimod.regular (Mon.mk A)) := by
  have := hθ.1.1
  refine ⟨fun hm => (h.vacuum ei).2.mp ?_, fun hs => h.isModularInvariant hθ hs i ei⟩
  exact Nat.cast_injective (R := k) (hm.vacuum.trans (Nat.cast_one (R := k)).symm)

end CatLib.TensorCategory
