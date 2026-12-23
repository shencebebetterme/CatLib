/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 10:27:26 +08:00
-/
module

public import CatLib.FusionCategory.Characters.Conjugacy.Maschke

/-! # Central elements in the simple coordinates of the adjoint algebra -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.CharacterTable
open CategoryTheory MonoidalCategory Limits Category
open scoped Classical TensorProduct
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option quotPrecheck false
universe u
variable (k : Type u) [Field k] [IsAlgClosed k] {C : Type (u+1)} [Category.{u} C]
    [FusionCategory k C] {I : C ⥤ Center C} (a : Center.forget C ⊣ I)
    (p : PivotalStructure C)
local notation "R" => k ⊗[ℤ] GrothendieckRing C
local notation "B" => (GrothendieckRing.compositionBasis (C := C) k).baseChange k
local notation "U" => I.obj (𝟙_ C)

def scalar : (𝟙_ C ⟶ 𝟙_ C) ≃ₗ[k] k :=
  End.linearEquiv.symm.trans (TensorCategory.unitEndEquiv (k := k) (C := C)).symm.toLinearEquiv

omit [IsAlgClosed k] in
theorem scalar_smul (r : k) : scalar k (r • 𝟙 (𝟙_ C)) = r := by
  change (TensorCategory.unitEndEquiv (k := k) (C := C)).symm (r • 1) = r
  rw [map_smul,map_one,smul_eq_mul,mul_one]

def pairing {Y : C} (x : 𝟙_ C ⟶ Y) (f : Y ⟶ 𝟙_ C) : k := scalar k (x ≫ f)

omit [IsAlgClosed k] in
theorem pair_character (x : 𝟙_ C ⟶ (U).1) (X : C) (r : k)
    (h : x ▷ X ≫ adjointAction k a X = r • (λ_ X).hom) :
    pairing k x (internalCharacter k a p X) = r * pivotalDimension k p X := by
  have co : tensorRightHomLinearEquiv k (𝟙_ C) X (Xᘁ) X (λ_ X).hom = η_ X (Xᘁ) := by
    change (ρ_ (𝟙_ C)).inv ≫ _ ◁ η_ X (Xᘁ) ≫ (α_ _ _ _).inv ≫ (λ_ X).hom ▷ _ = _
    monoidal
  have cap : η_ X (Xᘁ) ≫ pivotalCap p X = pivotalDimension k p X • 𝟙 _ :=
    quantumDimension_asHom k (p.iso.hom.app X)
  rw [pairing,character_comp,h]
  change scalar k (tensorRightHomLinearEquiv k (𝟙_ C) X (Xᘁ) X _ ≫ _) = _
  rw [map_smul,co,Linear.smul_comp,cap,smul_smul,scalar_smul]

/-- Divide the character pairing by the corresponding simple dimension. -/
def centralValues : (𝟙_ C ⟶ (U).1) →ₗ[k] (SimpleClass C → k) :=
  LinearMap.pi fun i => (pivotalDimension k p i.rep)⁻¹ •
    ((scalar k).toLinearMap.comp (Linear.rightComp k (𝟙_ C) (internalCharacter k a p i.rep)))

theorem dim_ne (i : SimpleClass C) : pivotalDimension k p i.rep ≠ 0 :=
  simple_quantumDimension_ne_zero k (X := i.rep) (p.iso.app i.rep)

theorem values_action (x : 𝟙_ C ⟶ (U).1) (i : SimpleClass C) :
    x ▷ i.rep ≫ adjointAction k a i.rep = centralValues k a p x i • (λ_ i.rep).hom := by
  obtain ⟨r,e⟩ := endomorphism_simple_eq_smul_id k
    ((λ_ i.rep).inv ≫ x ▷ i.rep ≫ adjointAction k a i.rep)
  have w : x ▷ i.rep ≫ adjointAction k a i.rep = r • (λ_ i.rep).hom := by
    rw [← Iso.hom_inv_id_assoc (λ_ i.rep) (x ▷ i.rep ≫ _),← e,Linear.comp_smul,comp_id]
  have t : centralValues k a p x i = r := by
    change (pivotalDimension k p i.rep)⁻¹ * pairing k x (internalCharacter k a p i.rep) = _
    rw [pair_character k a p x i.rep r w,mul_comm r,inv_mul_cancel_left₀ (dim_ne k p i)]
  rw [t,w]

variable [Fintype (SimpleClass C)]

theorem values_bijective : Function.Bijective (centralValues k a p) := by
  let := FusionCategory.simpleUnit (C := C) k
  have eq : Module.finrank k (𝟙_ C ⟶ (U).1) = Module.finrank k (SimpleClass C → k) := by
    rw [simple_hom_finrank_swap k,finrank_classFunctions k a
      (IsMultifusionCategory.semisimple (k := k)),Module.finrank_pi]
  suffices h : Function.Surjective (centralValues k a p) from
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mpr h,h⟩
  intro v
  let := projective_of_semisimple (IsMultifusionCategory.semisimple (k := k)) (𝟙_ C)
  obtain ⟨x,h⟩ := exists_action k a (SimpleProjectiveCovers.choose k C)
    (split_of_isAlgClosed C k) (𝟙_ C) (fun i => v i • (λ_ i.rep).hom)
  refine ⟨x,funext fun i => ?_⟩
  change (pivotalDimension k p i.rep)⁻¹ * pairing k x (internalCharacter k a p i.rep) = _
  rw [pair_character k a p x i.rep (v i) (h i),mul_comm (v i),inv_mul_cancel_left₀ (dim_ne k p i)]

def elements : (SimpleClass C → k) ≃ₗ[k] (𝟙_ C ⟶ (U).1) :=
  (LinearEquiv.ofBijective _ (values_bijective k a p)).symm

theorem elements_action (v : SimpleClass C → k) (i : SimpleClass C) :
    elements k a p v ▷ i.rep ≫ adjointAction k a i.rep = v i • (λ_ i.rep).hom := by
  rw [values_action k a p]
  exact congrArg (fun w : SimpleClass C → k => w i • (λ_ i.rep).hom)
    ((elements k a p).symm_apply_apply v)

theorem elements_pair (v : SimpleClass C → k) (i : SimpleClass C) :
    pairing k (elements k a p v) (internalCharacter k a p i.rep) = v i * pivotalDimension k p i.rep :=
  pair_character k a p _ _ _ (elements_action k a p v i)

open MonObj
local notation "A" => Sigma.fst (I.obj (𝟙_ C))
local notation "μA" => Center.Hom.f (μ[Mon.X (TensorFunctor.inducedUnitAlgebra a)])

/-- The left regular action of a central element on the adjoint algebra. -/
def left (x : 𝟙_ C ⟶ (A)) : (A) ⟶ (A) :=
  (λ_ (A)).inv ≫ x ▷ (A) ≫ (μA)

theorem left_character (v : SimpleClass C → k) (i : SimpleClass C) :
    left k a (elements k a p v) ≫ internalCharacter k a p i.rep =
      v i • internalCharacter k a p i.rep := by
  let X := i.rep
  have h : left k a (elements k a p v) ▷ i.rep ≫ adjointAction k a i.rep =
      v i • adjointAction k a i.rep := by
    rw [left,comp_whiskerRight,comp_whiskerRight,assoc,assoc,adjointAction_mul,
      associator_naturality_left_assoc,← whisker_exchange_assoc,elements_action k a p v i,
      Linear.comp_smul,Linear.comp_smul,Linear.comp_smul]
    congr 1
    monoidal
  rw [character_comp,h,← id_comp (internalCharacter k a p i.rep),character_comp,
    id_whiskerRight,id_comp]
  change tensorRightHomLinearEquiv k (A) X (Xᘁ) X (v i • adjointAction k a X) ≫ pivotalCap p X =
    v i • (tensorRightHomLinearEquiv k (A) X (Xᘁ) X (adjointAction k a X) ≫ pivotalCap p X)
  rw [map_smul,Linear.smul_comp]

theorem elements_mul (v w : SimpleClass C → k) :
    elements k a p w ≫ left k a (elements k a p v) = elements k a p (v * w) := by
  apply (values_bijective k a p).injective
  funext i
  change (pivotalDimension k p i.rep)⁻¹ * scalar k ((_ ≫ _) ≫ internalCharacter k a p i.rep) =
    (pivotalDimension k p i.rep)⁻¹ * scalar k (_ ≫ internalCharacter k a p i.rep)
  rw [assoc,left_character,Linear.comp_smul,map_smul,smul_eq_mul]
  rw [show scalar k (elements k a p w ≫ internalCharacter k a p i.rep) = _ from elements_pair k a p w i,
    show scalar k (elements k a p (v * w) ≫ internalCharacter k a p i.rep) = _ from elements_pair k a p (v * w) i,
    Pi.mul_apply,mul_assoc (v i)]

end CatLib.FusionCenter.CharacterTable
