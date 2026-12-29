/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 14:54:58 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.Reynolds
public import CatLib.TensorCategory.RightExactTensorFunctor
public import CatLib.TensorCategory.Module.InducedPairing
public import CatLib.TensorCategory.Module.DualProjectors
public import CatLib.FusionCategory.Characters.Cointegral

/-! # From unimodularity of the dual to Reynolds ideals -/

@[expose] public section
noncomputable section
namespace CatLib.ActionEnd.Reynolds
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits Category MonObj TensorFunctor
open MonoidalOpposite DualModuleCategory FusionCenter
open scoped MonoidalLeftAction Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000
universe v
variable (k : Type v) [Field k] (C : Type (v+1)) (M : Type*) [Category.{v} C] [Category.{v} M]
    [FiniteTensorCategory k C] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [FiniteAbelianCategory k M]
local notation "D" => DualModuleCategory C M k
local notation "L" => liftAdj k C M
local notation "J" => centerAction C M k
local notation "H" => adj k C M
local notation "V" => forgetModule k C M
local notation "A" => action k C M
local notation "B" => Mon.X (inducedUnitAlgebra H)
local notation "Z" => Mon.X (inducedUnitAlgebra L)
attribute [local instance] endofunctorMonoidalCategory actionLeft_preservesFiniteColimits additiveRight

theorem lift_mul : (μ[Z]).f = μ[B] := by
  let e := (L).counit.app (𝟙_ D)
  let f := (H).counit.app (𝟙_ _)
  let t := Functor.LaxMonoidal.μ (A) B B
  have he : (V).map e = f := by
    apply ObjectProperty.hom_ext
    exact NatTrans.ext (funext (counit_app k C M))
  have r : (V).map (e ⊗ₘ e) = f ⊗ₘ f := by
    rw [← he,MonoidalCategory.tensorHom_def,MonoidalCategory.tensorHom_def,Functor.map_comp]
    rfl
  have eq := congrArg (V).map (TensorFunctor.inducedUnit_mul_counit (L))
  simp only [Functor.map_comp] at eq
  have wt : (V).map (Functor.LaxMonoidal.μ ((J) ⋙ Center.forget (D)) Z Z) = t := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext x
    change 𝟙 _ ≫ (αₗ B B x).inv = _
    let Y := mop (actionLeft M B)
    change 𝟙 _ ≫ (αₗ B B x).inv =
      (𝟙 (Y ⊗ Y) ≫ 𝟙 _ ≫ (𝟙 Y ⊗ₘ 𝟙 Y)).unmop.app x ≫ (αₗ B B x).inv
    rw [id_tensorHom_id,id_comp,id_comp,id_comp]
    exact (id_comp _).symm
  erw [wt] at eq
  change t ≫ (A).map (μ[Z]).f ≫ (V).map e =
    (V).map (e ⊗ₘ e) ≫ (V).map (λ_ (𝟙_ D)).hom at eq
  have un : (V).map (λ_ (𝟙_ D)).hom = (λ_ (𝟙_ (RightExactLinearFunctor k M M))).hom := by
    apply ObjectProperty.hom_ext
    apply NatTrans.ext
    funext m
    change 𝟙 m = (𝟙 m ≫ 𝟙 m) ≫ 𝟙 m
    simp
  rw [he,r,un] at eq
  apply ((H).homEquiv (B ⊗ B) (𝟙_ _)).symm.injective
  apply (cancel_epi t).mp
  exact eq.trans (TensorFunctor.inducedUnit_mul_counit (H)).symm

variable [IsAlgClosed k] [Nonempty (SimpleClass M)] (ex : IsExactModuleAction C M)
    (hi : IsIndecomposableModuleCategory k C M)
attribute [local instance] centerRigid

include ex hi in
theorem lift_colimits : PreservesFiniteColimits (lift k C M) := by
  let := finiteTensorOfExact k ex hi
  let := morita k C M
  obtain ⟨I,a⟩ := CentralEnd.finiteAdjunction k D
  let := CentralEnd.induction_preservesFiniteColimits k a
  let : PreservesFiniteColimits (lift k C M ⋙ J) :=
    preservesFiniteColimits_of_natIso (inductionIso k C M a).symm
  exact preservesFiniteColimits_of_reflects_of_preserves _ (J)

theorem exists_central_form (u : letI ft := finiteTensorOfExact k ex hi; letI := ft.rigid; letI := ft.abelian; IsUnimodularCategory (DualModuleCategory C M k)) :
    ∃ t : Z ⟶ 𝟙_ (Center C), PerfectEvaluation (μ[Z] ≫ t) := by
  let := finiteTensorOfExact k ex hi
  let := CentralEnd.finiteTensor k C
  let := (finiteTensorOfExact k ex hi).rigid
  let := (L).isLeftAdjoint
  let := morita k C M
  let := lift_colimits k C M ex hi
  let : ((J) ⋙ Center.forget (D)).PreservesMonomorphisms :=
    preservesMonomorphisms_of_rightExactMonoidal k _
  exact perfect_of_unimodular k (L) (center_unimodular k C) u

theorem exists_form (u : letI ft := finiteTensorOfExact k ex hi; letI := ft.rigid; letI := ft.abelian; IsUnimodularCategory (DualModuleCategory C M k)) :
    ∃ t : B ⟶ 𝟙_ C, PerfectEvaluation (μ[B] ≫ t) := by
  obtain ⟨t,h⟩ := exists_central_form k C M ex hi u
  obtain ⟨p,hp⟩ := h.pairing
  let q := mapExactPairing (Center.forget C) Z Z
  have e : q.evaluation' = μ[B] ≫ t.f := by
    change 𝟙 _ ≫ p.evaluation'.f ≫ 𝟙 _ = _
    rw [hp,id_comp,comp_id,← lift_mul]
    rfl
  exact ⟨t.f,e ▸ perfectEvaluation q⟩

/-- Corollary 6.5 for the dual of a nonzero indecomposable exact module. -/
def ofUnimodular (u : letI ft := finiteTensorOfExact k ex hi; letI := ft.rigid; letI := ft.abelian; IsUnimodularCategory (DualModuleCategory C M k)) (n : ℕ) :
    Loewy.functions k C M n ≃ₗ[k] reynolds k M n := by
  let t := (exists_form k C M ex hi u).choose
  have ht : PerfectEvaluation (μ[B] ≫ t) := (exists_form k C M ex hi u).choose_spec
  exact forQuotient k C M ht.pairing.choose t ex hi ht.pairing.choose_spec
    (quotient k (Loewy.stage k n))

end CatLib.ActionEnd.Reynolds
