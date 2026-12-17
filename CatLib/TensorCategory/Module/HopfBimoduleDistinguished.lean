/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 00:26:31 +08:00
-/
module

public import CatLib.TensorCategory.Module.HopfBimoduleObject
public import CatLib.TensorCategory.Module.HopfBimoduleSocle
public import CatLib.TensorCategory.Module.HopfBimoduleInjective
public import CatLib.TensorCategory.Module.FusionInternalHom
public import CatLib.TensorCategory.Distinguished.Tensor

/-! # The distinguished invertible object from Hopf bimodules (EGNO 7.18.7)

Let `P` cover the unit and let `R` be the distinguished simple object.
The injectives `P ⊠ Pᘁ` and `[1,P]` have a common simple subobject
`Rᘁ ⊠ 1`. Hence the latter admits a nonzero map to `1 ⊠ R`. By the
two adjunctions on p. 174 this gives a nonzero map from the projective
cover of `Rᘁ` to the object defined by (7.59).
-/

@[expose] public section
noncomputable section
namespace CatLib.HopfBimodule
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits ModuleInternalHom
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

universe u v w
variable {k : Type*} [Field k] {C : Type u} {E : Type w} [Category.{v} C] [Category.{v} E]
  [FiniteTensorCategory k C] [FiniteTensorCategory k E]
  [MonoidalLeftAction E C] [LinearModuleCategory E C k]
  {H : C → E} (h : ∀ V, ModuleInternalHom E (𝟙_ C) V (H V))

open scoped TensorProduct CategoryTheory.Prod
attribute [local instance 2000] RightRigidCategory.rightDual LeftRigidCategory.leftDual

variable [IsAlgClosed k] (J : C × C ⥤ E) (e : J ⋙ actionRight E (𝟙_ C) ≅ tensor C)
    (hom : ∀ P Q X Y : C, ((P ⟶ Q) ⊗[k] (X ⟶ Y)) ≃ₗ[k] (J.obj (P, X) ⟶ J.obj (Q, Y)))
    (hom_tmul : ∀ (P Q X Y : C) (f : P ⟶ Q) (g : X ⟶ Y),
      hom P Q X Y (f ⊗ₜ[k] g) = J.map (f ×ₘ g))
    (proj : ∀ (P Q : C) [Projective P] [Projective Q], Projective (J.obj (P, Q)))

include k in
/-- The two simple subobjects needed in the exterior product. -/
theorem unitCover_socles {P R : C} {p : P ⟶ 𝟙_ C} {q : (Pᘁ : C) ⟶ R} [Simple R]
    (hp : IsProjectiveCover p) (hq : IsProjectiveCover q) :
    (∃ i : (Rᘁ : C) ⟶ P, Mono i) ∧ (∃ j : 𝟙_ C ⟶ (Pᘁ : C), Mono j) := by
  have := hp.epi
  have := hq.epi
  have hR : IsDistinguishedObject R := ⟨inferInstance, P, p, q, hp, hq⟩
  have sp : (ShortComplex.mk _ _ (kernel.condition p)).ShortExact :=
    { exact := ShortComplex.exact_kernel p }
  have sq : (ShortComplex.mk _ _ (kernel.condition q)).ShortExact :=
    { exact := ShortComplex.exact_kernel q }
  have : Mono (pᘁ) := (rightDual_shortExact k _ sp).mono_f
  have : Mono (ᘁq) := (leftDual_shortExact k _ sq).mono_f
  let a := (hR.isTensorInvertible k).dualIso (ᘁR : C) (Rᘁ : C)
  let b := leftDualIso (LeftRigidCategory.leftDual (Pᘁ : C)).exact
    (RightRigidCategory.rightDual P).exact
  let u := rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit
  exact ⟨⟨a.inv ≫ (ᘁq) ≫ b.hom, inferInstance⟩, ⟨u.inv ≫ pᘁ, inferInstance⟩⟩

include h e hom_tmul proj in
/-- The nonvanishing case of (7.60), without choosing a decomposition into
indecomposable injectives. -/
theorem exists_hom_from_internalHom {P R : C} {p : P ⟶ 𝟙_ C} {q : (Pᘁ : C) ⟶ R}
    [Simple R] (hp : IsProjectiveCover p) (hq : IsProjectiveCover q)
    [Simple (J.obj ((Rᘁ : C), 𝟙_ C))] :
    ∃ g : H P ⟶ J.obj (𝟙_ C, R), g ≠ 0 := by
  have := RingCategory.simpleUnit (C := C) k
  have hR : IsDistinguishedObject R := ⟨inferInstance, P, p, q, hp, hq⟩
  have hs := ((hR.isTensorInvertible k).dual (Rᘁ : C)).simple
  have : Simple ((𝟭 C).obj (Rᘁ : C)) := hs
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := unitCover_socles (k := k) hp hq
  have := hp.projective
  have := projective_dual P
  have := proj P (Pᘁ : C)
  have := injective_of_projective (J.obj (P, (Pᘁ : C)))
  have := projective_internalHom h P
  have := injective_of_projective (H P)
  let : (actionRight E (𝟙_ C)).Additive := Functor.additive_of_preserves_binary_products _
  let t := (leftSection J e).app (Rᘁ : C)
  have : Simple (((Prod.sectL C (𝟙_ C) ⋙ J) ⋙ actionRight E (𝟙_ C)).obj (Rᘁ : C)) :=
    Simple.of_iso t
  let z := actingHomLinearEquiv k (h P) (J.obj ((Rᘁ : C), 𝟙_ C))
  let n := z.symm (t.hom ≫ i)
  have nz : n ≠ 0 := (map_ne_zero_iff _ z.symm.injective).mpr fun hz =>
    Simple.not_isZero _ (IsZero.of_mono_eq_zero (t.hom ≫ i) hz)
  have := mono_of_nonzero_from_simple nz
  exact exists_map_to_exterior_top k J hom hom_tmul hp hq i j n

omit [IsAlgClosed k] in
include h e in
/-- Transpose a nonzero map along the tensor and internal-Hom adjunctions.
The second factor has the reversed tensor product. -/
theorem exists_from_cover_tensor {P R D : C} (a : H D ≅ (H (𝟙_ C))ᘁ)
    (factor : J.obj (𝟙_ C, (Rᘁ : C)) ⊗ J.obj (P, 𝟙_ C) ≅ J.obj (P, (Rᘁ : C)))
    (ev : J.obj (𝟙_ C, (Rᘁ : C)) ⊗ J.obj (𝟙_ C, R) ≅ 𝟙_ E)
    (inv : IsTensorInvertible (J.obj (𝟙_ C, (Rᘁ : C))))
    (g : H P ⟶ J.obj (𝟙_ C, R)) (hg : g ≠ 0) :
    ∃ f : P ⊗ (Rᘁ : C) ⟶ D, f ≠ 0 := by
  let S := J.obj (𝟙_ C, (Rᘁ : C))
  let B := J.obj (P, 𝟙_ C)
  let A := H (𝟙_ C)
  have := inv.isEquivalence_tensorLeft
  let t : S ⊗ (B ⊗ A) ≅ J.obj (P, (Rᘁ : C)) ⊗ A :=
    (α_ S B A).symm ≪≫ whiskerRightIso factor A
  let m := (freeLeftUnderlyingIso h J e P).hom ≫ g
  have hm : m ≠ 0 := fun z => hg ((cancel_epi (freeLeftUnderlyingIso h J e P).hom).mp
    (by simpa [m] using z))
  let n := (tensorLeft S).map m
  have hn : n ≠ 0 := fun z => hm ((tensorLeft S).map_injective (z.trans (Functor.map_zero _ _ _).symm))
  let : (actionRight E (𝟙_ C)).Additive := Functor.additive_of_preserves_binary_products _
  let r : (S ⊗ (B ⊗ A) ⟶ S ⊗ J.obj (𝟙_ C, R)) ≃ₗ[k] (P ⊗ (Rᘁ : C) ⟶ D) :=
    Linear.homCongr k t ev ≪≫ₗ
    tensorRightHomLinearEquiv k _ A (Aᘁ : E) (𝟙_ E) ≪≫ₗ
    Linear.homCongr k (Iso.refl _) ((λ_ (Aᘁ : E)) ≪≫ a.symm) ≪≫ₗ
    actingHomLinearEquiv k (h D) (J.obj (P, (Rᘁ : C))) ≪≫ₗ
    Linear.homCongr k (e.app (P, (Rᘁ : C))) (Iso.refl D)
  exact ⟨r n, (map_ne_zero_iff _ r.injective).mpr hn⟩

variable (mul : ∀ X Y Z W : C, J.obj (X, Y) ⊗ J.obj (Z, W) ≅ J.obj (X ⊗ Z, W ⊗ Y))

omit [IsAlgClosed k] [MonoidalLeftAction E C] [LinearModuleCategory E C k] in
include mul in
/-- The factorwise product, with reversed second factor, carries pairs
of invertible objects to invertible objects. -/
theorem invertible_exterior (unit : 𝟙_ E ≅ J.obj (𝟙_ C, 𝟙_ C)) {X Y : C}
    (hx : IsTensorInvertible X) (hy : IsTensorInvertible Y) :
    IsTensorInvertible (J.obj (X, Y)) := by
  obtain ⟨X', ⟨a⟩, ⟨b⟩⟩ := hx
  obtain ⟨Y', ⟨c⟩, ⟨d⟩⟩ := hy
  exact ⟨J.obj (X', Y'), ⟨mul _ _ _ _ ≪≫ J.mapIso (a.prod d) ≪≫ unit.symm⟩,
    ⟨mul _ _ _ _ ≪≫ J.mapIso (b.prod c) ≪≫ unit.symm⟩⟩

variable [Functor.Additive (Prod.sectL C (𝟙_ C) ⋙ J)]
    (q : QuasiTensorStructure k (Prod.sectL C (𝟙_ C) ⋙ J))

include h e hom_tmul proj mul q in
/-- EGNO 7.18.7 for any solution of the underlying isomorphism (7.59).
The inputs on the exterior product are its Hom formula, preservation of
projective pairs, the tensor product on pure objects and the quasi-tensor
left section. No decomposition into indecomposables is required in `E`. -/
theorem iso_dual_of_distinguished {R D : C} (hR : IsDistinguishedObject R)
    (a : H D ≅ (H (𝟙_ C))ᘁ) : Nonempty (D ≅ (Rᘁ : C)) := by
  have := RingCategory.simpleUnit (C := C) k
  have := RingCategory.simpleUnit (C := E) k
  have := (invertible_of_dualIso h J e q a).simple
  have ir := hR.isTensorInvertible k
  let S : C := Rᘁ
  have invS := ir.dual S
  have := invS.simple
  have := (invertible_exterior J mul q.unitIso invS isTensorInvertible_unit).simple
  obtain ⟨sR, P, p, t, hp, ht⟩ := hR
  obtain ⟨g, hg⟩ := exists_hom_from_internalHom h J e hom hom_tmul proj hp ht
  let factor : J.obj (𝟙_ C, S) ⊗ J.obj (P, 𝟙_ C) ≅ J.obj (P, S) :=
    mul _ _ _ _ ≪≫ J.mapIso ((λ_ P).prod (λ_ S))
  have := (ir.pairing_isIso S).2
  let ev : J.obj (𝟙_ C, S) ⊗ J.obj (𝟙_ C, R) ≅ 𝟙_ E :=
    mul _ _ _ _ ≪≫ J.mapIso ((λ_ (𝟙_ C)).prod (asIso (η_ R S)).symm) ≪≫ q.unitIso.symm
  obtain ⟨f, hf⟩ := exists_from_cover_tensor h J e a factor ev
    (invertible_exterior J mul q.unitIso isTensorInvertible_unit invS) g hg
  have := invS.isEquivalence_tensorRight
  have := simple_obj (tensorRight S) (𝟙_ C)
  obtain ⟨d, hd⟩ := ((hp.map_of_equivalence (tensorRight S)).homToSimpleEquiv k D).surjective f
  have nz : d ≠ 0 := by
    intro z
    exact hf (hd.symm.trans (by rw [z, map_zero]))
  have := isIso_of_hom_simple nz
  exact ⟨(asIso d).symm ≪≫ λ_ S⟩

include hom_tmul proj mul q in
/-- The dual regular Hopf bimodule determines the dual of the distinguished
invertible object, independently of all choices of internal Homs. -/
theorem dualObject_iso (ex : IsExactModuleAction E C) {R : C} (hR : IsDistinguishedObject R) :
    Nonempty (dualObject h ex J e ≅ (Rᘁ : C)) :=
  iso_dual_of_distinguished h J e hom hom_tmul proj mul q hR (dualObjectUnderlying h ex J e)

end CatLib.HopfBimodule
