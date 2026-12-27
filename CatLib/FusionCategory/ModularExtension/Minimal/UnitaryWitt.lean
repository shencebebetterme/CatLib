/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 14:13:55 +08:00
-/
module

public import CatLib.FusionCategory.ModularExtension.Minimal.UnitaryGroup
public import CatLib.FusionCategory.Witt.SurfaceModels

/-!
# Witt classes of unitary modular extensions of super vector spaces

The relative product realizes addition of the ambient Witt classes.
This identifies the unitary extension group with the entire kernel of
super base change and compares diagonal condensation with every braided
Deligne product of the two inputs.

Lan–Kong–Wen, Theorem 4.26. The formulation follows quantum-topology
4934c65, R0492, copyright 2026 Anthropic PBC, Apache-2.0.
-/

@[expose] public section
noncomputable section
namespace CatLib.TensorCategory.Mext

open CategoryTheory Fermionic.Extension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

/-- The class of the center has a unitary representative over the original base. -/
theorem exists_center :
    ∃ A : ModularExtension (SVec ℂ),
      LinearBraidedEquivalence.Over ℂ (Center.ofBraided (SVec ℂ)) A.ι ∧ A.cls = 1 := by
  obtain ⟨A,h⟩ := Quotient.exists_rep (1 : Mext (SVec ℂ))
  exact ⟨A, (cls_eq_one_iff A).mp h, h⟩

/-- The Witt class map identifies modular extensions of super vector spaces with
the kernel of base change. -/
def wittEquiv : Mext (SVec ℂ) ≃* Multiplicative (SuperWitt.baseChange ℂ).ker where
  toEquiv := equivMinimalSVec.trans (kernelEquiv.trans (Multiplicative.ofAdd : _ ≃ _))
  map_mul' x y := by
    change Multiplicative.ofAdd (kernelEquiv (forgetEquiv (x * y))) =
      Multiplicative.ofAdd (kernelEquiv (forgetEquiv x) + kernelEquiv (forgetEquiv y))
    rw [map_mul, ← add_eq_mul]
    exact congrArg Multiplicative.ofAdd (map_add kernelEquiv.addEquiv _ _)

@[simp] theorem wittEquiv_cls (A : ModularExtension (SVec ℂ)) :
    (wittEquiv A.cls).toAdd.val = Witt.classOf A.toMinimal.X := rfl

/-- Two extensions are equivalent over the marked fermion if and only if
the underlying categories are Witt equivalent. -/
theorem cls_eq_iff_stablyEquivalent (A B : ModularExtension (SVec ℂ)) :
    A.cls = B.cls ↔ Witt.StablyEquivalent A.toMinimal.X B.toMinimal.X := by
  rw [← Witt.class_eq_iff_stablyEquivalent, ← wittEquiv_cls, ← wittEquiv_cls, Subtype.val_inj,
    Multiplicative.toAdd.injective.eq_iff, wittEquiv.injective.eq_iff]

/-- Condensing the diagonal fermion preserves the sum of the two Witt classes. -/
theorem witt_add {A G R : ModularExtension (SVec ℂ)} (h : IsProductOverSVec A G R) :
    Witt.classOf A.toMinimal.X + Witt.classOf G.toMinimal.X = Witt.classOf R.toMinimal.X := by
  rw [← wittEquiv_cls, ← wittEquiv_cls, ← wittEquiv_cls, ← (mul_eq_iff A G R).mpr h, map_mul]
  rfl

/-- A diagonal condensation is Witt equivalent to any realization of the
braided Deligne product, irrespective of the object universe of the latter. -/
theorem witt_deligne {A G R : ModularExtension (SVec ℂ)} (h : IsProductOverSVec A G R)
    {P : Type*} [Category.{0} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
    [MonoidalPreadditive P] [MonoidalLinear ℂ P] [BraidedCategory P]
    (T : A.carrier × G.carrier ⥤ P) [T.Monoidal]
    (hd : IsDeligneProduct ℂ T) (hb : IsProdBraided T) :
    ∃ W : Witt.Model ℂ, Nonempty (LinearBraidedEquivalence ℂ W.C P) ∧
      Witt.StablyEquivalent R.toMinimal.X W := by
  have := A.isMinimalExtension.isFusion
  have := G.isMinimalExtension.isFusion
  have := hd.isFusion
  let _ := AdmitsMultitensor.rigidCategory ℂ P
  let _ := AdmitsFusion.withDuals ℂ P
  let _ := BraidedFusionCategory.ofExisting ℂ P
  let _ := Abelian.hasFiniteBiproducts (C := P)
  have nd := hasTrivialMugerCenter_iff_isMugerNondegenerate.mp
    (hasTrivialMugerCenter_of_isDeligneProduct hd hb A.isMinimalExtension.hasTrivialMugerCenter
      G.isMinimalExtension.hasTrivialMugerCenter)
  let Z : NondegenerateBraidedFusion ℂ := ⟨P,nd⟩
  obtain ⟨W,⟨e⟩⟩ := Z.exists_wittModel
  refine ⟨W, ⟨e⟩, (Witt.class_eq_iff_stablyEquivalent _ _).mp ((witt_add h).symm.trans ?_)⟩
  exact (Witt.Product.ofDeligneModels (X := A.toMinimal.X) (Y := G.toMinimal.X)
    (Z := W) (C := A.toMinimal.X) (D := G.toMinimal.X) (P := Z) .refl .refl e.symm T hd hb).add

end CatLib.TensorCategory.Mext
