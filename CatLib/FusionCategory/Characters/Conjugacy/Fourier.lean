/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 10:29:13 +08:00
-/
module

public import CatLib.FusionCategory.Characters.Conjugacy.CentralElements

/-! # Fourier inversion for pivotal fusion categories without sphericality -/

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
local notation "A" => Sigma.fst (U)
local notation "D" => fusionDualClass (C := C) k
local notation "G" => categoricalDimOfIso k (fun i : SimpleClass C => p.iso.app i.rep)

def functions : (R) ≃ₗ[k] ((A) ⟶ 𝟙_ C) :=
  (equivalence k a p).toLinearEquiv.trans (classFunctionEquiv k a)

@[simp] theorem functions_basis (i : SimpleClass C) :
    functions k a p ((B) i) = internalCharacter k a p i.rep :=
  classFunctionMap_basis k a p i

def d (i : SimpleClass C) := pivotalDimension k p i.rep

theorem dual_dim (i : SimpleClass C) : d k p ((D) i) = pivotalDimension k p (i.repᘁ : C) := by
  let := simple_rightDual k i.rep
  exact congrArg (TensorCategory.unitEndEquiv (k := k) (C := C)).symm
    (pivotalDimension_iso p (SimpleClass.repOfIso (i.repᘁ : C)))

variable [Fintype (SimpleClass C)]

theorem dual_dual (i : SimpleClass C) : (D) ((D) i) = i :=
  fusionDualClass_involutive k i

/-- The cointegral of (6.8) in the character basis. -/
def normalized : (A) ⟶ 𝟙_ C :=
  ∑ i : SimpleClass C, (d k p ((D) i) / (G)) • internalCharacter k a p i.rep

/-- Dualization of the central action, in the coordinates of (6.2). -/
def antipode (x : 𝟙_ C ⟶ (A)) : 𝟙_ C ⟶ (A) :=
  elements k a p (fun i => (elements k a p).symm x ((D) i))

/-- Fourier transform using the multiplication of the adjoint algebra. -/
def transform (x : 𝟙_ C ⟶ (A)) : (A) ⟶ 𝟙_ C :=
  left k a (antipode k a p x) ≫ normalized k a p

theorem transform_elements (v : SimpleClass C → k) :
    transform k a p (elements k a p v) =
      ∑ i : SimpleClass C, (d k p ((D) i) / (G) * v ((D) i)) • internalCharacter k a p i.rep := by
  simp only [transform,antipode,LinearEquiv.symm_apply_apply,normalized,Preadditive.comp_sum,
    Linear.comp_smul,left_character,smul_smul]

def projector (i : SimpleClass C) : 𝟙_ C ⟶ (A) :=
  elements k a p (Pi.single i 1)

theorem transform_projector (i : SimpleClass C) :
    transform k a p (projector k a p i) =
      (d k p i / (G)) • internalCharacter k a p ((D) i).rep := by
  rw [projector,transform_elements,Finset.sum_eq_single ((D) i)]
  · rw [dual_dual,Pi.single_eq_same,mul_one]
  · intro j _ h
    have n : (D) j ≠ i := fun e => h ((dual_dual k j).symm.trans (congrArg (D) e))
    rw [Pi.single_eq_of_ne n,mul_zero,zero_smul]
  · simp

/-- Coordinates of the inverse transform. -/
def inverseValues (f : (A) ⟶ 𝟙_ C) (i : SimpleClass C) : k :=
  ((G) / d k p i) * (B).repr ((functions k a p).symm f) ((D) i)

variable (n : categoricalDimOfIso k (fun i : SimpleClass C => p.iso.app i.rep) ≠ 0)
include n

theorem transform_inverse (f : (A) ⟶ 𝟙_ C) :
    transform k a p (elements k a p (inverseValues k a p f)) = f := by
  rw [transform_elements]
  have h := congrArg (functions k a p) ((B).sum_repr ((functions k a p).symm f))
  rw [LinearEquiv.apply_symm_apply,map_sum] at h
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
  rw [map_smul,functions_basis,inverseValues,dual_dual,← mul_assoc,div_mul_div_cancel₀ n,
    div_self (show d k p ((D) i) ≠ 0 from dim_ne k p _),one_mul]

theorem inverse_transform (x : 𝟙_ C ⟶ (A)) :
    elements k a p (inverseValues k a p (transform k a p x)) = x := by
  obtain ⟨v,rfl⟩ := (elements k a p).surjective x
  apply congrArg (elements k a p)
  funext i
  have t : (functions k a p).symm (transform k a p (elements k a p v)) =
      ∑ j : SimpleClass C, (d k p ((D) j) / (G) * v ((D) j)) • (B) j := by
    apply (functions k a p).injective
    simp only [LinearEquiv.apply_symm_apply,transform_elements,map_sum,map_smul,functions_basis]
  simp only [inverseValues,t,map_sum,map_smul,Finsupp.finsetSum_apply,Finsupp.smul_apply,
    Module.Basis.repr_self,Finsupp.single_apply,smul_eq_mul,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,dual_dual]
  rw [← mul_assoc,div_mul_div_cancel₀ (show d k p i ≠ 0 from dim_ne k p _),div_self n,one_mul]

/-- The Fourier equivalence from central elements to class functions. -/
def fourier (n : categoricalDimOfIso k (fun i : SimpleClass C => p.iso.app i.rep) ≠ 0) :
    (𝟙_ C ⟶ (A)) ≃ₗ[k] ((A) ⟶ 𝟙_ C) :=
  LinearEquiv.symm {
    toFun := fun f => elements k a p (inverseValues k a p f)
    invFun := transform k a p
    left_inv := transform_inverse k a p n
    right_inv := inverse_transform k a p n
    map_add' := fun f g => by
      rw [← map_add]
      congr 1
      funext i
      simp only [inverseValues,map_add,Finsupp.add_apply,mul_add,Pi.add_apply]
    map_smul' := fun t f => by
      rw [RingHom.id_apply,← map_smul]
      congr 1
      funext i
      simp only [inverseValues,map_smul,Finsupp.smul_apply,Pi.smul_apply,smul_eq_mul]
      rw [mul_left_comm] }

/-- Corrected inverse in (6.10). The denominator uses the dual label. -/
theorem inverse_character (i : SimpleClass C) :
    (fourier k a p n).symm (internalCharacter k a p i.rep) =
      ((G) / d k p ((D) i)) • projector k a p ((D) i) := by
  apply (fourier k a p n).injective
  rw [LinearEquiv.apply_symm_apply,map_smul]
  change _ = _ • transform k a p _
  rw [transform_projector,dual_dual,smul_smul,div_mul_div_cancel₀
    (show d k p ((D) i) ≠ 0 from dim_ne k p _),div_self n,one_smul]

theorem printed_iff (i : SimpleClass C) :
    (fourier k a p n).symm (internalCharacter k a p i.rep) =
      ((G) / d k p i) • projector k a p ((D) i) ↔ d k p i = d k p ((D) i) := by
  rw [inverse_character]
  have nz : projector k a p ((D) i) ≠ 0 := by
    rw [projector,ne_eq,map_eq_zero_iff _ (elements k a p).injective]
    exact fun h => (one_ne_zero : (1 : k) ≠ 0) (by simpa using congrFun h ((D) i))
  rw [smul_left_inj nz,div_eq_div_iff (show d k p ((D) i) ≠ 0 from dim_ne k p _)
    (show d k p i ≠ 0 from dim_ne k p _),mul_right_inj' n]

end CatLib.FusionCenter.CharacterTable
