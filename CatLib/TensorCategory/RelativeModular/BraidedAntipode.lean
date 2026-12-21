/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-21 17:22:30 +08:00
-/
module

public import CatLib.TensorCategory.RelativeModular.BraidedFormula
public import CatLib.TensorCategory.Module.RegularAlgebraModule
public import CatLib.CategoryTheory.Abelian.CentralSubquotients

/-! # Bijectivity of the antipode of a braided Hopf object

Apply the other fusion isomorphism to the regular module. Precomposing
with (id ⊗ S) Δ gives S followed by the inclusion along the unit.
This proves monicity, hence invertibility by finite length.
-/

@[expose] public section
noncomputable section
namespace CatLib.CentralHopf
open CategoryTheory MonoidalCategory Category
open scoped MonObj ComonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {C : Type*} [Category* C] [MonoidalCategory C]

open BraidedCategory Bimonad
open scoped HopfObj

variable [BraidedCategory C] (H : C) [HopfObj H]

def other : H ⊗ H ⟶ H ⊗ H :=
  H ◁ Δ[H] ≫ (α_ _ _ _).inv ≫ (β_ H H).hom ▷ H ≫ (α_ _ _ _).hom ≫ H ◁ μ[H]

@[reassoc] theorem cross_pair :
    H ◁ (𝒮[H] ⊗ₘ 𝒮[H]) ≫ (α_ H H H).inv ≫ (β_ H H).hom ▷ H ≫ (α_ H H H).hom =
      (α_ H H H).inv ≫ (β_ H H).hom ▷ H ≫ (α_ H H H).hom ≫
        𝒮[H] ▷ (H ⊗ H) ≫ H ◁ H ◁ 𝒮[H] := by
  rw [MonoidalCategory.tensorHom_def,whiskerLeft_comp,assoc,associator_inv_naturality_right_assoc,
    associator_inv_naturality_middle_assoc,whisker_exchange_assoc,← comp_whiskerRight_assoc,
    braiding_naturality_right]
  monoidal

theorem antipode_other :
    Δ[H] ≫ H ◁ 𝒮[H] ≫ other H = 𝒮[H] ≫ (ρ_ H).inv ≫ H ◁ η[H] := by
  calc
    _ = Δ[H] ≫ Δ[H] ▷ H ≫ (β_ (H ⊗ H) H).hom ≫ 𝒮[H] ▷ (H ⊗ H) ≫
          H ◁ (H ◁ 𝒮[H] ≫ μ[H]) := by
      unfold other
      rw [← whiskerLeft_comp_assoc,HopfObj.antipode_comul,whiskerLeft_comp,assoc,
        braiding_tensor_left_hom,ComonObj.comul_assoc_assoc,whiskerLeft_comp,assoc,cross_pair_assoc]
      monoidal
    _ = _ := by
      rw [← whisker_exchange,← braiding_naturality_left_assoc,
        ← comp_whiskerRight_assoc,HopfObj.antipode_right,comp_whiskerRight,assoc,
        ComonObj.counit_comul_assoc,braiding_naturality_left_assoc,
        braiding_tensorUnit_left,assoc,whisker_exchange]
      monoidal

theorem other_eq :
    other H = (λ_ H).inv ▷ H ≫ (braided H).split (𝟙_ C) H ≫
      ((𝟙_ C) ⊗ H) ◁ μ[H] ≫ (λ_ H).hom ▷ H := by
  unfold other Central.split cross
  change _ = (λ_ H).inv ▷ H ≫ ((𝟙_ C ⊗ H) ◁ Δ[H] ≫
    (α_ _ _ _).hom ≫ (𝟙_ C) ◁ (α_ _ _ _).inv ≫ (𝟙_ C) ◁ (β_ H H).hom ▷ H ≫
      (𝟙_ C) ◁ (α_ _ _ _).hom ≫ (α_ _ _ _).inv) ≫ _
  monoidal

section
variable (k : Type*) [Field k] {V : Type*} [Category* V] [FiniteMultitensorCategory k V]
    [BraidedCategory V] (A : V) [HopfObj A]

include k in
theorem other_iso : IsIso (other A) := by
  let r := braided A
  let := r.bimonad
  let T := rightModuleMonad A
  let h := (fusion_iff k T).mpr (r.fusion r.S r.left r.right)
  let M := RightModules.regular A
  let := (leftFusion_iff T).mp h (𝟙_ V) M
  have q : IsIso ((braided A).split (𝟙_ V) A ≫ (𝟙_ V ⊗ A) ◁ μ[A]) :=
    T.forget.map_isIso (leftOperator (𝟙_ V) M)
  rw [other_eq,← assoc ((braided A).split _ _)]
  infer_instance

include k in
theorem antipode_iso : IsIso 𝒮[A] := by
  have := other_iso k A
  have m : Mono (Δ[A] ≫ A ◁ 𝒮[A]) := by
    exact mono_of_mono_fac (show (Δ[A] ≫ A ◁ 𝒮[A]) ≫ A ◁ ε[A] = (ρ_ A).inv by
      rw [assoc,← whiskerLeft_comp,HopfObj.antipode_counit,ComonObj.comul_counit])
  have : Mono 𝒮[A] := mono_of_mono_fac ((antipode_other A).symm.trans (assoc _ _ _).symm)
  exact (LocallyFinite.finite_length (k := k) A).isIso_of_mono _

end
end CatLib.CentralHopf
