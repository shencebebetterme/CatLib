/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 10:56:11 +08:00
-/
module

public import CatLib.FusionCategory.Characters.Fourier.Pairing

/-! # The trace formula for an arbitrary unimodular finite tensor category -/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.Integrals
open CategoryTheory MonoidalCategory Limits Category Contraction
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option quotPrecheck false
universe u
variable (k : Type u) [Field k] [IsAlgClosed k] {C : Type (u+1)} [Category.{u} C]
    [FiniteTensorCategory k C] {I : C ⥤ Center C} (a : Center.forget C ⊣ I)
    (h : IsUnimodularCategory C) (l : I.obj (𝟙_ C) ⟶ 𝟙_ (Center C)) (nz : l ≠ 0)
local notation "U" => I.obj (𝟙_ C)
local notation "A" => Sigma.fst (U)
local notation "M" => MonObj.mul (X := Mon.X (TensorFunctor.inducedUnitAlgebra a))
local notation "u₀" => MonObj.one (X := Mon.X (TensorFunctor.inducedUnitAlgebra a))
local notation "ε₀" => NatTrans.app (Adjunction.counit a) (𝟙_ C)

theorem from_unit (t : 𝟙_ (Center C) ⟶ (U)) :
    t.f = (t.f ≫ (ε₀)) ≫ (u₀).f := by
  let := RingCategory.simpleUnit (C := C) k
  obtain ⟨c,e⟩ := endomorphism_simple_eq_smul_id k (X := 𝟙_ C) (t.f ≫ (ε₀))
  have w : c • (u₀) = t := by
    apply (a.homEquiv _ _).symm.injective
    change (c • (u₀).f) ≫ (ε₀) = t.f ≫ (ε₀)
    rw [Linear.smul_comp,inducedUnit_one_counit]
    exact e
  erw [← e,Linear.smul_comp,id_comp]
  exact congrArg Center.Hom.f w.symm

/-- The centrality of the cup suffices to evaluate the product with a class function. -/
theorem cup_product (d : 𝟙_ (Center C) ⟶ (U) ⊗ (U)) (g : End (U)) :
    (d ≫ g.asHom ▷ (U) ≫ (M)).f =
      (d.f ≫ (A) ◁ (ε₀) ≫ (ρ_ (A)).hom) ≫ classFunctionEquiv k a g ≫ (u₀).f := by
  rw [from_unit k a]
  change ((d.f ≫ g.asHom.f ▷ (A) ≫ (M).f) ≫ (ε₀)) ≫ _ = _
  rw [assoc d.f _ (ε₀),assoc _ (M).f,inducedUnit_mul_counit,classFunctionEquiv_apply]
  simp only [assoc,tensorHom_def']
  erw [← whisker_exchange_assoc,unitors_equal,rightUnitor_naturality_assoc,
    rightUnitor_naturality_assoc]

/-- Drinfeld trace, computed by a braided closure as on p. 22. -/
def drinfeldTrace (Z : Center C) (g : End Z) : 𝟙_ C ⟶ 𝟙_ C :=
  (closure (HasRightDual.exact (X := Z)) g.asHom).f

theorem closure_eq (g : End (U)) :
    drinfeldTrace k (U) g =
      ((frobeniusPairing k a h l nz).coevaluation' ≫ g.asHom ▷ (U) ≫ (M) ≫ l).f := by
  rw [drinfeldTrace,closure_independent _ (frobeniusPairing k a h l nz),Contraction.closure,
    evaluation_eq]
  erw [IsCommMonObj.mul_comm_assoc (X := (TensorFunctor.inducedUnitAlgebra a).X)]

/-- Shimizu 5.7 in End(1). The two factors are the pairing with the integral
and the value of the cointegral on the unit. -/
theorem trace_formula (g : End (U)) :
    drinfeldTrace k (U) g = (canonicalIntegral k a h l nz ≫ classFunctionEquiv k a g) ≫
      ((u₀).f ≫ l.f) := by
  rw [closure_eq k a h l nz,← assoc _ (M),← assoc _ _ l,Center.comp_f,
    cup_product k a,canonicalIntegral,second,cup_eq]
  simp only [assoc]

include nz h in
theorem class_trace (f : (A) ⟶ 𝟙_ C) {t : 𝟙_ C ⟶ (A)}
    (ht : LeftInvariant (M).f (ε₀) t) (e : t ≫ l.f = 𝟙 _) :
    drinfeldTrace k (U) ((classFunctionEquiv k a).symm f) = (t ≫ f) ≫ ((u₀).f ≫ l.f) := by
  rw [trace_formula k a h l nz,LinearEquiv.apply_symm_apply,canonical_unique k a h l nz ht e]

end CatLib.FusionCenter.Integrals
