/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 11:12:28 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad.Double.Coend
public import CatLib.TensorCategory.Center.FiniteMugerCriterion
import Canon.Lemmas.TensorCat.Shimizu.DualTranslation
import Canon.Lemmas.TensorCat.Shimizu.Nondegenerate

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
namespace CatLib.FusionCenter
open CategoryTheory Limits MonoidalCategory
universe u
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts

section Comparison
variable {C : Type*} [Category* C] [Abelian C]

private theorem finiteLength_of_series {X : C} (s : ObjectCompositionSeries X) :
    TensorCat.HasFiniteLength X := by
  induction s with
  | zero h => exact .zero _ h
  | snoc S h simple _ ih => exact .step S.f S.g S.zero h.mono_f ⟨h.gIsCokernel⟩ ih simple

private theorem finiteAbelian (k : Type*) [Field k] [Linear k C] [FiniteAbelianCategory k C] :
    TensorCat.IsFiniteAbelian k C where
  abelian := ⟨inferInstance, rfl⟩
  finite_hom := LocallyFinite.hom_finite (k := k)
  hasFiniteLength X := (LocallyFinite.finite_length (k := k) X).elim finiteLength_of_series
  enoughProjectives := inferInstance
  finite_simples := by
    let := SimpleClass.fintype k C
    let e := (Fintype.equivFin (SimpleClass C)).symm
    refine ⟨_,fun i => (e i).rep,fun _ => inferInstance,fun X hX => ?_⟩
    obtain ⟨i,hi⟩ := e.surjective (SimpleClass.of X)
    exact ⟨i,⟨by change X ≅ (e i).rep; rw [hi]; exact (SimpleClass.repOfIso X).symm⟩⟩

private theorem trivialMuger_iff [MonoidalCategory C] [BraidedCategory C]
    [MonoidalPreadditive C] :
    TensorCat.HasTrivialMugerCenter C ↔ IsMugerNondegenerate C := by
  constructor
  · intro h
    funext X
    apply propext
    constructor
    · intro hx
      obtain ⟨n,b,⟨hb⟩,⟨e⟩⟩ := h X hx
      exact ⟨n,⟨e ≪≫ biproduct.uniqueUpToIso _ hb⟩⟩
    · rintro ⟨n,⟨e⟩⟩ Y _
      exact ((Centralizes.biproduct_right (fun _ : Fin n => 𝟙_ C)
        (fun _ => (Centralizes.unit_left Y).symm)).of_mono_right e.hom).symm
  · intro h X hx
    have hx' : IsSumOfTensorUnits X := le_of_eq h X hx
    obtain ⟨n,he⟩ := hx'
    exact ⟨n,biproduct.bicone _,⟨biproduct.isBilimit _⟩,he⟩
end Comparison

/-- The coend defining the canonical Hopf algebra exists for finite tensor categories. -/
theorem hasCoend_of_finiteTensor (k : Type u) [Field k] [IsAlgClosed k] (C : Type (u+1))
    [Category.{u} C] [FiniteTensorCategory k C] :
    HasCoend (HopfDouble.integrand (𝟭 C) (𝟭 C)) := by
  let := finiteAbelian (C := C) k
  let : Simple (𝟙_ C) := RingCategory.simpleUnit k
  obtain ⟨P,_,_,_,T,_,hT⟩ := TensorCat.IsFiniteAbelian.exists_isDeligneTensorProduct k C C
  obtain ⟨M,hM,_,_,⟨ψ⟩⟩ := hT.exists_multiplication ⟨inferInstance⟩
  obtain ⟨A,_,j,_,_,_,hA⟩ := TensorCat.exists_coend_on_deligneSquare hT hM ψ
  have h := TensorCat.isRightDualCoend_toRightCoendLeg hA
  let i := TensorCat.toRightCoendLeg fun X : C => (ψ.inv.app X).app (ᘁX : C) ≫ M.map (j X)
  let c : Cowedge (HopfDouble.integrand (𝟭 C) (𝟭 C)) :=
    Cowedge.mk (M.obj A) i h.dinatural
  have hdesc (s : Cowedge (HopfDouble.integrand (𝟭 C) (𝟭 C))) :
      ∃! g : M.obj A ⟶ s.pt, ∀ X : C, i X ≫ g = s.π X :=
    h.universal s.π (fun _ _ f => Cowedge.condition s f)
  refine ⟨⟨c,Multicofork.IsColimit.mk _ (fun s => (hdesc s).choose) ?_ ?_⟩⟩
  · exact fun s X => (hdesc s).choose_spec.1 X
  · exact fun s g hg => (hdesc s).choose_spec.2 g hg

section Pairing
variable {C : Type*} [Category* C] [MonoidalCategory C] {F : C}

/-- The transpose obtained by bending the second input of the form to the right. -/
def pairingTranspose [HasRightDual F] (ω : F ⊗ F ⟶ 𝟙_ C) : F ⟶ Fᘁ :=
  tensorRightHomEquiv F F (Fᘁ) (𝟙_ C) ω ≫ (λ_ (Fᘁ)).hom

/-- Pair an element of the coend with the second input. -/
def pairingMap (ω : F ⊗ F ⟶ 𝟙_ C) (a : 𝟙_ C ⟶ F) : F ⟶ 𝟙_ C :=
  (λ_ F).inv ≫ a ▷ F ≫ ω

theorem bijective_pairingMap_of_isIso [HasRightDual F] {ω : F ⊗ F ⟶ 𝟙_ C}
    (h : IsIso (pairingTranspose ω)) : Function.Bijective (pairingMap ω) := by
  apply TensorCat.isWeaklyFactorizablePairing_of_isNondegeneratePairing
  simpa only [pairingTranspose, tensorRightHomEquiv, TensorCat.IsNondegeneratePairing,
    TensorCat.pairingTranspose, Equiv.coe_fn_mk, Category.assoc] using h

variable [RightRigidCategory C] [BraidedCategory C]

/-- On a pair of universal components the canonical pairing is double braiding
between the middle two strands followed by the two evaluations. -/
def IsCoendPairing (i : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F) (ω : F ⊗ F ⟶ 𝟙_ C) : Prop :=
  ∀ X Y : C, (i X ⊗ₘ i Y) ≫ ω =
    (α_ (Xᘁ : C) X ((Yᘁ : C) ⊗ Y)).hom ≫
      (Xᘁ : C) ◁ ((α_ X (Yᘁ : C) Y).inv ≫ (doubleBraiding X (Yᘁ : C)).hom ▷ Y ≫
        (α_ X (Yᘁ : C) Y).hom) ≫
      (α_ (Xᘁ : C) X ((Yᘁ : C) ⊗ Y)).inv ≫
      (ε_ X (Xᘁ : C) ⊗ₘ ε_ Y (Yᘁ : C)) ≫ (λ_ (𝟙_ C)).hom

local notation "H" => HopfDouble.integrand (𝟭 C) (𝟭 C)
variable [HasCoend (HopfDouble.integrand (𝟭 C) (𝟭 C))]

omit [BraidedCategory C] in
private theorem dualCoend : TensorCat.IsRightDualCoend (coend H) (coend.ι H) := by
  refine ⟨fun _ _ f => coend.condition H f, ?_⟩
  intro Z g hg
  refine ⟨coend.desc (F := H) g hg,coend.ι_desc (F := H) g hg,fun f hf => ?_⟩
  exact coend.hom_ext (F := H) fun j => (hf j).trans (coend.ι_desc (F := H) g hg j).symm

/-- The universal coend in any right rigid braided category has a unique
pairing with the specified values on the components. -/
theorem existsUnique_coendPairing :
    ∃! ω, IsCoendPairing (coend.ι H) ω := by
  obtain ⟨ω,hω,hu⟩ := TensorCat.existsUnique_isRightCoendPairing (dualCoend (C := C))
  exact ⟨ω,hω.2,fun f hf => hu f ⟨dualCoend,hf⟩⟩

variable (C) in
/-- The Hopf pairing on the coend `∫ Xᘁ ⊗ X`. -/
def coendPairing : coend H ⊗ coend H ⟶ 𝟙_ C :=
  (existsUnique_coendPairing (C := C)).choose

theorem coendPairing_spec : IsCoendPairing (coend.ι H) (coendPairing C) :=
  (existsUnique_coendPairing (C := C)).choose_spec.1

end Pairing

section Shimizu
variable (k : Type u) [Field k] [IsAlgClosed k] {C : Type (u+1)}
  [Category.{u} C] [FiniteTensorCategory k C] [BraidedCategory C]
  [HasCoend (HopfDouble.integrand (𝟭 C) (𝟭 C))]

local notation "ω" => coendPairing C

/-- Injectivity on elements of the coend already detects triviality of the
Müger center. This direction needs no dimension comparison of the two Hom spaces. -/
theorem isMugerNondegenerate_of_injective_pairingMap
    (h : Function.Injective (pairingMap ω)) : IsMugerNondegenerate C := by
  let := finiteAbelian (C := C) k
  let : Simple (𝟙_ C) := RingCategory.simpleUnit k
  obtain ⟨hc,hp⟩ := (TensorCat.isRightCoendPairing_iff_isLeftCoendPairing
    (dualCoend (C := C)) ω).mp ⟨dualCoend, coendPairing_spec⟩
  exact trivialMuger_iff.mp (TensorCat.hasTrivialMugerCenter_of_injective_pairing
    (k := k) hc hp h)

/-- The transpose of the canonical Hopf pairing is invertible if the Müger
center is trivial. We only need an auxiliary factorization functor here. -/
theorem isIso_pairingTranspose_of_isMugerNondegenerate
    (h : IsMugerNondegenerate C) : IsIso (pairingTranspose ω) := by
  let := finiteAbelian (C := C) k
  let : Simple (𝟙_ C) := RingCategory.simpleUnit k
  obtain ⟨hc,hp⟩ := (TensorCat.isRightCoendPairing_iff_isLeftCoendPairing
    (dualCoend (C := C)) ω).mp ⟨dualCoend, coendPairing_spec⟩
  obtain ⟨P,_,_,_,T,G,hG⟩ :=
    TensorCat.exists_isFactorizationFunctor (k := k) (C := C) ⟨inferInstance⟩
  have hω := hG.isNondegeneratePairing_of_hasTrivialMugerCenter (trivialMuger_iff.mpr h) hc hp
  simpa only [pairingTranspose, tensorRightHomEquiv, TensorCat.IsNondegeneratePairing,
    TensorCat.pairingTranspose, Equiv.coe_fn_mk, Category.assoc] using hω

/-- The pairing criterion without a choice of Deligne product. -/
theorem isIso_pairingTranspose_iff_muger :
    IsIso (pairingTranspose ω) ↔ IsMugerNondegenerate C :=
  ⟨fun h => isMugerNondegenerate_of_injective_pairingMap k
    (bijective_pairingMap_of_isIso h).injective,
    isIso_pairingTranspose_of_isMugerNondegenerate k⟩

/-- Weak factorizability and Müger nondegeneracy coincide. -/
theorem bijective_pairingMap_iff_muger :
    Function.Bijective (pairingMap ω) ↔ IsMugerNondegenerate C :=
  ⟨fun h => isMugerNondegenerate_of_injective_pairingMap k h.injective,
    fun h => bijective_pairingMap_of_isIso ((isIso_pairingTranspose_iff_muger k).mpr h)⟩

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
      Function.Bijective (pairingMap ω), IsMugerNondegenerate C] := by
  tfae_have 1 ↔ 2 := (isFactorizable_iff_isIso_pairingTranspose k T).symm
  tfae_have 2 ↔ 3 := isFactorizable_iff_bijective_pairingMap k T
  tfae_have 3 ↔ 4 := bijective_pairingMap_iff_muger k
  tfae_finish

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

end CatLib.FusionCenter
