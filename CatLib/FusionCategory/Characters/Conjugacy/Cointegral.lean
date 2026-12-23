/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 10:48:38 +08:00
-/
module

public import CatLib.FusionCategory.Characters.Conjugacy.Frobenius
public import CatLib.FusionCategory.Integrals.ModularObject

/-! # The cointegral line in the character basis -/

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
variable [Fintype (SimpleClass C)]
local notation "A" => Sigma.fst (U)
local notation "D" => fusionDualClass (C := C) k
local notation "G" => categoricalDimOfIso k (fun i : SimpleClass C => p.iso.app i.rep)
local notation "o" => fusionUnitClass (C := C) k
open CharacterProjector Integrals
local notation "η₀" => Center.Hom.f (MonObj.one (X := Mon.X (TensorFunctor.inducedUnitAlgebra a)))
local notation "ε₀" => NatTrans.app (Adjunction.counit a) (𝟙_ C)

def dimension : (R) →ₐ[k] k := extendCharacterScalars k (pivotalCharacterOver k p)

theorem dimension_basis (i : SimpleClass C) : dimension k p ((B) i) = d k p i := by
  rw [dimension,Module.Basis.baseChange_apply,GrothendieckRing.compositionBasis_apply,
    extendCharacterScalars,Algebra.TensorProduct.lift_tmul,map_one,one_mul]
  exact pivotalCharacterOver_of k p i.rep

omit [Fintype (SimpleClass C)] [IsAlgClosed k] in
theorem unit_action (X : C) : (η₀) ▷ X ≫ adjointAction k a X = (λ_ X).hom := by
  let t := MonObj.one (X := (TensorFunctor.inducedUnitAlgebra a).X)
  have e : t.f ▷ X ≫ ((U).2.β X).hom = ((𝟙_ (Center C)).2.β X).hom ≫ X ◁ t.f := t.comm X
  rw [adjointAction,← assoc,e,assoc,← whiskerLeft_comp_assoc,inducedUnit_one_counit]
  change ((λ_ X).hom ≫ (ρ_ X).inv) ≫ _ = _
  simp

theorem dimension_pair (x : R) : pairing k (η₀) (functions k a p x) = dimension k p x := by
  rw [← (B).sum_repr x]
  simp only [map_sum,map_smul,functions_basis,dimension_basis,pairing,Preadditive.comp_sum,
    Linear.comp_smul]
  apply Finset.sum_congr rfl
  intro i _
  have e := pair_character k a p (η₀) i.rep 1 (by rw [unit_action,one_smul])
  rw [one_mul] at e
  exact congrArg (_ • ·) e

/-- The cointegral equation implies the left eigenvector identity (6.6). -/
theorem cointegral_mul (y : R) (h : IsCointegral a (functions k a p y)) (x : R) :
    x * y = dimension k p x • y := by
  have eq : (η₀) ≫ functions k a p x = dimension k p x • 𝟙 (𝟙_ C) := by
    apply (scalar k).injective
    rw [scalar_smul]
    exact dimension_pair k a p x
  apply (functions k a p).injective
  rw [map_smul]
  change classFunctionEquiv k a (equivalence k a p (x*y)) = _
  rw [map_mul,classFunctionEquiv_mul]
  change (a.unit.app (U)).f ≫ (I.map (functions k a p y)).f ≫ functions k a p x = _
  rw [← assoc,h,assoc,eq,Linear.comp_smul,comp_id]

def dualRegular := theta k (dimension k p).toLinearMap

theorem dualRegular_ne : dualRegular k p ≠ 0 := by
  intro h
  have t := tau_theta k (dimension k p).toLinearMap 1
  change tau k (1 * dualRegular k p) = dimension k p 1 at t
  rw [h,mul_zero,map_zero,map_one] at t
  exact zero_ne_one t

theorem dualRegular_expansion :
    functions k a p (dualRegular k p) = ∑ i : SimpleClass C,
      d k p ((D) i) • internalCharacter k a p i.rep := by
  change functions k a p (∑ i : SimpleClass C, dimension k p ((B) ((D) i)) • (B) i) = _
  simp only [map_sum,map_smul,functions_basis,dimension_basis]

omit [Fintype (SimpleClass C)] [IsAlgClosed k] in
theorem cointegral_scale (f : (A) ⟶ 𝟙_ C) (h : IsCointegral a f) (c : k) :
    IsCointegral a (c • f) := by
  obtain ⟨l,rfl⟩ := (cointegral_iff a f).mp h
  exact (cointegral_iff a _).mpr ⟨c • l,rfl⟩

/-- A nonzero categorical cointegral exists even when the global dimension vanishes. -/
theorem dualRegular_cointegral : IsCointegral a (functions k a p (dualRegular k p)) := by
  have dim := cointegral_dimension k a (FusionCategory.isUnimodular k)
  obtain ⟨l,n⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (by omega :
    0 < Module.finrank k ((U) ⟶ 𝟙_ (Center C)))
  obtain ⟨y,e⟩ := (functions k a p).surjective l.f
  have h : IsCointegral a (functions k a p y) := (cointegral_iff a _).mpr ⟨l,e.symm⟩
  have w : y = tau k y • dualRegular k p :=
    (eigen_iff k (dimension k p) y).mp (cointegral_mul k a p y h)
  have z : tau k y ≠ 0 := by
    intro t
    rw [t,zero_smul] at w
    rw [w,map_zero] at e
    exact n (Center.Hom.ext e.symm)
  have v := cointegral_scale k a _ h (tau k y)⁻¹
  rwa [← map_smul,show (tau k y)⁻¹ • y = dualRegular k p from
    (inv_smul_eq_iff₀ z).mpr w] at v

/-- Lemma 6.3 for the convolution product, transported via the character equivalence. -/
theorem cointegral_test (y : R) :
    IsCointegral a (functions k a p y) ↔ ∀ x,
      x * y = pairing k (η₀) (functions k a p x) • y := by
  simp_rw [dimension_pair]
  refine ⟨cointegral_mul k a p y,fun h => ?_⟩
  rw [(eigen_iff k (dimension k p) y).mp h,map_smul]
  exact cointegral_scale k a _ (dualRegular_cointegral k a p) _

theorem normalized_eq :
    normalized k a p = (G)⁻¹ • functions k a p (dualRegular k p) := by
  rw [dualRegular_expansion,Finset.smul_sum,normalized]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_smul,div_eq_mul_inv,mul_comm]

theorem normalized_cointegral : IsCointegral a (normalized k a p) := by
  rw [normalized_eq]
  exact cointegral_scale k a _ (dualRegular_cointegral k a p) _

theorem volume : dimension k p (dualRegular k p) = (G) := by
  change dimension k p (∑ i : SimpleClass C, dimension k p ((B) ((D) i)) • (B) i) = _
  simp only [map_sum,map_smul,dimension_basis,smul_eq_mul,dual_dim,
    categoricalDimOfIso_eq_pivotal_sum k p]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem normalized_unit (n : (G) ≠ 0) : pairing k (η₀) (normalized k a p) = 1 := by
  rw [normalized_eq,← map_smul,dimension_pair,map_smul,volume,smul_eq_mul,inv_mul_cancel₀ n]

end CatLib.FusionCenter.CharacterTable
