/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 11:12:28 +08:00
-/
module
public import CatLib.TensorCategory.Functor.Equivalence.Laws
public import CatLib.Modular.MugerNondegeneracy
public import CatLib.TensorCategory.BraidedAutoequivalence

public import CatLib.TensorCategory.Center.FiniteCentralizer
public import CatLib.TensorCategory.Center.FactorizationComparison
public import CatLib.TensorCategory.Center.Shimizu.DualTranslation
import CatLib.CategoryTheory.Abelian.Compatible
import CatLib.TensorCategory.Center.Shimizu.Nondegenerate

/-! # The canonical Hopf pairing and Shimizu's nondegeneracy theorem

We use the coend of `Xᘁ ⊗ X` in the braided category itself. Its universal
maps and its pairing are expressed in Mathlib's right-dual convention.
The proof for finite tensor categories uses the coend and transparent-object
arguments of quantum-topology R959–961 (revision 4934c65), with CatLib's
Deligne product criterion for factorizability.

Reference: K. Shimizu, *Non-degeneracy conditions for braided finite tensor
categories*, Theorem 1.1.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory Limits MonoidalCategory
universe u
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

namespace FusionCenter

section Pairing
variable {C : Type*} [Category* C] [MonoidalCategory C] {F : C}

/-- The transpose obtained by bending the second input of the form to the right. -/
abbrev pairingTranspose [HasRightDual F] (ω : F ⊗ F ⟶ 𝟙_ C) : F ⟶ Fᘁ :=
  TensorCategory.pairingTranspose ω

/-- Pair an element of the coend with the second input. -/
def pairingMap (ω : F ⊗ F ⟶ 𝟙_ C) (a : 𝟙_ C ⟶ F) : F ⟶ 𝟙_ C :=
  (λ_ F).inv ≫ a ▷ F ≫ ω

theorem bijective_pairingMap_of_isIso [HasRightDual F] {ω : F ⊗ F ⟶ 𝟙_ C}
    (h : IsIso (pairingTranspose ω)) : Function.Bijective (pairingMap ω) :=
  TensorCategory.isWeaklyFactorizablePairing_of_isNondegeneratePairing h

variable [RightRigidCategory C] [BraidedCategory C]

/-- On a pair of universal components the canonical pairing is double braiding
between the middle two strands followed by the two evaluations. -/
def IsCoendPairing (i : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F) (ω : F ⊗ F ⟶ 𝟙_ C) : Prop :=
  ∀ X Y : C, (i X ⊗ₘ i Y) ≫ ω = TensorCategory.rightCoendPairingTangle X Y

local notation "H" => HopfDouble.integrand (𝟭 C) (𝟭 C)
variable [HasCoend (HopfDouble.integrand (𝟭 C) (𝟭 C))]

omit [BraidedCategory C] in
private theorem dualCoend : CatLib.TensorCategory.IsRightDualCoend (coend H) (coend.ι H) := by
  refine ⟨fun _ _ f => coend.condition H f, ?_⟩
  intro Z g hg
  refine ⟨coend.desc (F := H) g hg,coend.ι_desc (F := H) g hg,fun f hf => ?_⟩
  exact coend.hom_ext (F := H) fun j => (hf j).trans (coend.ι_desc (F := H) g hg j).symm

/-- The universal coend in any right rigid braided category has a unique
pairing with the specified values on the components. -/
theorem existsUnique_coendPairing :
    ∃! ω, IsCoendPairing (coend.ι H) ω := by
  obtain ⟨ω,hω,hu⟩ := CatLib.TensorCategory.existsUnique_isRightCoendPairing (dualCoend (C := C))
  exact ⟨ω,hω.2,fun f hf => hu f ⟨dualCoend,hf⟩⟩

variable (C) in
/-- The Hopf pairing on the coend `∫ Xᘁ ⊗ X`. -/
def coendPairing : coend H ⊗ coend H ⟶ 𝟙_ C :=
  (existsUnique_coendPairing (C := C)).choose

theorem coendPairing_spec : IsCoendPairing (coend.ι H) (coendPairing C) :=
  (existsUnique_coendPairing (C := C)).choose_spec.1

theorem isRightCoendPairing :
    TensorCategory.IsRightCoendPairing (coend H) (coend.ι H) (coendPairing C) :=
  ⟨dualCoend, coendPairing_spec⟩

end Pairing

section Existence
variable (k : Type*) [Field k] (C : Type*) [Category* C]
    [FiniteMultitensorCategory k C] [BraidedCategory C]
open TensorCategory

/-- The coend and its unique pairing exist even without simplicity of the unit. -/
theorem exists_rightCoendPairing :
    ∃ (F : C) (i : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F),
      IsRightDualCoend F i ∧ ∃! ω, IsRightCoendPairing F i ω := by
  let := hasCoend_of_finiteTensor k C
  have h := dualCoend (C := C)
  exact ⟨_, _, h, existsUnique_isRightCoendPairing h⟩

/-- The corresponding existence and uniqueness for the left-dual presentation. -/
theorem exists_leftCoendPairing :
    ∃ (F : C) (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F),
      IsDualCoend (𝟭 C) F i ∧ ∃! ω, IsLeftCoendPairing F i ω := by
  obtain ⟨F, i, h, -⟩ := exists_rightCoendPairing k C
  have h' := h.isDualCoend_toLeftCoendLeg
  exact ⟨F, _, h', existsUnique_isLeftCoendPairing h'⟩

end Existence
end FusionCenter

namespace TensorCategory
open FusionCenter

/-- Use the same pairing in the left-dual convention. -/
theorem IsRightCoendPairing.toLeft {C : Type*} [Category* C] [MonoidalCategory C]
    [LeftRigidCategory C] [RightRigidCategory C] [BraidedCategory C]
    {F : C} {i : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {ω : F ⊗ F ⟶ 𝟙_ C}
    (h : IsRightCoendPairing F i ω) : IsLeftCoendPairing F (toLeftCoendLeg i) ω :=
  (isRightCoendPairing_iff_isLeftCoendPairing h.1 ω).mp h

variable (k : Type u) [Field k] [IsAlgClosed k] {C : Type (u+1)}
    [Category.{u} C] [FiniteTensorCategory k C] [BraidedCategory C]
    {F : C} {ω : F ⊗ F ⟶ 𝟙_ C}

omit [IsAlgClosed k] in
/-- A finite tensor category admits a right exact factorization functor. -/
theorem exists_factorizationFunctor (C : Type (u+1)) [Category.{u} C]
    [FiniteTensorCategory k C] [BraidedCategory C] :
    ∃ (P : Type (u+1)) (_ : Category.{u} P) (_ : Preadditive P) (_ : Linear k P)
      (T : C ⥤ C ⥤ P) (G : P ⥤ Center C), IsFactorizationFunctor k T G := by
  let := AdmitsFiniteAbelian.ofExisting (C := C) k
  exact exists_isFactorizationFunctor (k := k) (C := C) ⟨inferInstance⟩

/-- Existential form of factorizability, without specifying a Deligne square. -/
theorem exists_factorizationEquivalence_iff_muger :
    (∃ (P : Type (u+1)) (_ : Category.{u} P) (_ : Preadditive P) (_ : Linear k P)
      (T : C ⥤ C ⥤ P) (G : P ⥤ Center C), IsFactorizationFunctor k T G ∧ G.IsEquivalence) ↔
    IsMugerNondegenerate C := by
  constructor
  · rintro ⟨P, _, _, _, T, G, hG, he⟩
    exact hG.isEquivalence_iff_muger.mp he
  · intro hm
    obtain ⟨P, c, a, l, T, G, hG⟩ := exists_factorizationFunctor k C
    exact ⟨P, c, a, l, T, G, hG, hG.isEquivalence_iff_muger.mpr hm⟩

namespace IsLeftCoendPairing
variable {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}

theorem muger_of_injective (h : IsLeftCoendPairing F i ω)
    (hinj : Function.Injective (pairingMap ω)) : IsMugerNondegenerate C := by
  let := AdmitsFiniteAbelian.ofExisting (C := C) k
  let : Simple (𝟙_ C) := RingCategory.simpleUnit k
  exact hasTrivialMugerCenter_iff_isMugerNondegenerate.mp
    (hasTrivialMugerCenter_of_injective_pairing (k := k) h.1 h.2 hinj)

theorem nondegenerate_iff_muger (h : IsLeftCoendPairing F i ω) :
    IsNondegeneratePairing ω ↔ IsMugerNondegenerate C := by
  refine ⟨fun hn => h.muger_of_injective k
    (isWeaklyFactorizablePairing_of_isNondegeneratePairing hn).injective, fun hm => ?_⟩
  let := AdmitsFiniteAbelian.ofExisting (C := C) k
  let : Simple (𝟙_ C) := RingCategory.simpleUnit k
  obtain ⟨P, _, _, _, T, G, hG⟩ := exists_factorizationFunctor k C
  exact hG.isNondegeneratePairing_of_hasTrivialMugerCenter
    (hasTrivialMugerCenter_iff_isMugerNondegenerate.mpr hm) h.1 h.2

/-- R961, with an arbitrary choice of the coend of `X ⊗ ᘁX`. -/
theorem weaklyFactorizable_iff_muger (h : IsLeftCoendPairing F i ω) :
    IsWeaklyFactorizablePairing ω ↔ IsMugerNondegenerate C :=
  ⟨fun hw => h.muger_of_injective k hw.injective, fun hm =>
    isWeaklyFactorizablePairing_of_isNondegeneratePairing ((h.nondegenerate_iff_muger k).mpr hm)⟩

end IsLeftCoendPairing

namespace IsRightCoendPairing
variable {i : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F}

/-- R959–960, for any given coend, its pairing and any factorization functor.
Neither a chosen Deligne model nor a chosen abelian structure on its domain
is required. -/
theorem shimizu_tfae (h : IsRightCoendPairing F i ω)
    {P : Type (u+1)} [Category.{u} P] [Preadditive P] [Linear k P]
    {T : C ⥤ C ⥤ P} {G : P ⥤ Center C} (hG : IsFactorizationFunctor k T G) :
    List.TFAE [IsNondegeneratePairing ω, G.IsEquivalence,
      IsWeaklyFactorizablePairing ω, IsMugerNondegenerate C] := by
  tfae_have 1 ↔ 4 := h.toLeft.nondegenerate_iff_muger k
  tfae_have 2 ↔ 4 := hG.isEquivalence_iff_muger
  tfae_have 3 ↔ 4 := h.toLeft.weaklyFactorizable_iff_muger k
  tfae_finish

end IsRightCoendPairing
end TensorCategory

namespace FusionCenter
section Shimizu
variable (k : Type u) [Field k] [IsAlgClosed k] {C : Type (u+1)}
  [Category.{u} C] [FiniteTensorCategory k C] [BraidedCategory C]
  [HasCoend (HopfDouble.integrand (𝟭 C) (𝟭 C))]

local notation "ω" => coendPairing C

/-- Injectivity on elements of the coend already detects triviality of the
Müger center. This direction needs no dimension comparison of the two Hom spaces. -/
theorem isMugerNondegenerate_of_injective_pairingMap
    (h : Function.Injective (pairingMap ω)) : IsMugerNondegenerate C :=
  isRightCoendPairing.toLeft.muger_of_injective k h

/-- The transpose of the canonical Hopf pairing is invertible if the Müger
center is trivial. We only need an auxiliary factorization functor here. -/
theorem isIso_pairingTranspose_of_isMugerNondegenerate
    (h : IsMugerNondegenerate C) : IsIso (pairingTranspose ω) :=
  (isRightCoendPairing.toLeft.nondegenerate_iff_muger k).mpr h

/-- The pairing criterion without a choice of Deligne product. -/
theorem isIso_pairingTranspose_iff_muger :
    IsIso (pairingTranspose ω) ↔ IsMugerNondegenerate C :=
  isRightCoendPairing.toLeft.nondegenerate_iff_muger k

/-- Weak factorizability and Müger nondegeneracy coincide. -/
theorem bijective_pairingMap_iff_muger :
    Function.Bijective (pairingMap ω) ↔ IsMugerNondegenerate C :=
  isRightCoendPairing.toLeft.weaklyFactorizable_iff_muger k

variable {P : Type (u+1)} [Category.{u} P] [Abelian P] [Linear k P]
    (T : DeligneTensorProduct.{u,u+1} k C C P)

/-- Factorizability for CatLib's center lift can be tested on the coend alone. -/
theorem isFactorizable_iff_isIso_pairingTranspose :
    IsFactorizable k C T ↔ IsIso (pairingTranspose ω) :=
  (isFactorizable_iff_muger_finite k C T).trans (isIso_pairingTranspose_iff_muger k).symm

/-- Factorizability can already be tested on morphisms out of the tensor unit. -/
theorem isFactorizable_iff_bijective_pairingMap :
    IsFactorizable k C T ↔ Function.Bijective (pairingMap ω) :=
  (isFactorizable_iff_muger_finite k C T).trans (bijective_pairingMap_iff_muger k).symm

/-- Shimizu's four conditions, for any Deligne square of a braided finite
tensor category over an algebraically closed field. -/
theorem shimizu_tfae_of_hasCoend : List.TFAE
    [IsIso (pairingTranspose ω), IsFactorizable k C T,
      Function.Bijective (pairingMap ω), IsMugerNondegenerate C] :=
  isRightCoendPairing.shimizu_tfae k (centerLift_isFactorizationFunctor T)

end Shimizu

/-- Shimizu's Theorem 1.1, including existence of the coend. No coend
or pairing data are required from the caller. -/
theorem shimizu_tfae (k : Type u) [Field k] [IsAlgClosed k] {C : Type (u+1)}
    [Category.{u} C] [FiniteTensorCategory k C] [BraidedCategory C]
    {P : Type (u+1)} [Category.{u} P] [Abelian P] [Linear k P]
    (T : DeligneTensorProduct.{u,u+1} k C C P) :
    letI := hasCoend_of_finiteTensor k C
    List.TFAE [IsIso (pairingTranspose (coendPairing C)), IsFactorizable k C T,
      Function.Bijective (pairingMap (coendPairing C)), IsMugerNondegenerate C] := by
  let := hasCoend_of_finiteTensor k C
  exact shimizu_tfae_of_hasCoend k T

end FusionCenter
end CatLib
