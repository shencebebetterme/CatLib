/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 16:19:51 +08:00
-/
module
public import CatLib.HopfAlgebra.FiniteModuleRep.FiniteRigid

public import CatLib.HopfAlgebra.FiniteModuleRep.LeftKernel.CharacterTest
public import CatLib.HopfAlgebra.HigherIndicators.Returns

/-! # A multiplicative trace on a coideal gives a fusion character -/

@[expose] public section
noncomputable section
namespace CatLib.HopfImage
open CategoryTheory Coalgebra FiniteModuleRep LeftCoideal HopfAlgebra IntegralPairing
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable {𝕜 H : Type u} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [Ring H] [HopfAlgebra 𝕜 H] [FiniteDimensional 𝕜 H]
    [IsSemisimpleRing H] [Fintype (SimpleClass (FiniteModuleRep 𝕜 H))]
local notation "C" => FiniteModuleRep 𝕜 H
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid
local instance traceLabelFusion : FusionCategory 𝕜 (C) := semisimpleFusion 𝕜 H
local notation "K" => fusionMatrixAlgebra («C» := FiniteModuleRep 𝕜 H) 𝕜

open MonoidalCategory

omit [IsAlgClosed 𝕜] [CharZero 𝕜] [IsSemisimpleRing H] [Fintype (SimpleClass (FiniteModuleRep 𝕜 H))]
  [FiniteDimensional 𝕜 H] in
theorem trace_retract (v : H) {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) (e : f ≫ g = 𝟙 X) :
    LinearMap.trace 𝕜 _ ((g ≫ f).hom.hom ∘ₗ Y.ρ v) = LinearMap.trace 𝕜 _ (X.ρ v) := by
  refine (LinearMap.trace_comp_comm' (g.hom.hom ∘ₗ Y.ρ v) f.hom.hom).trans ?_
  congr 1
  apply LinearMap.ext
  intro x
  change g.hom.hom (Y.ρ v (f.hom.hom x)) = _
  rw [← f.comm]
  exact congrArg (fun t : X ⟶ X => t.hom.hom (X.ρ v x)) e

omit [CharZero 𝕜] in
theorem trace_label {V : Submodule 𝕜 H} (h : Stable V) {v : H} (hv : v ∈ V)
    (norm : counit (R := 𝕜) v = 1)
    (line : ∀ (Y : C) (x : H), x ∈ V → LinearMap.trace 𝕜 _ (Y.ρ x) =
      counit (R := 𝕜) x * LinearMap.trace 𝕜 _ (Y.ρ v)) :
    ∃ μ : K →+* 𝕜, Labels V μ := by
  let d (Y : C) := LinearMap.trace 𝕜 _ (Y.ρ v)
  have iso {X Y : C} (e : X ≅ Y) : d X = d Y := by
    have w := trace_retract v e.hom e.inv e.hom_inv_id
    rw [e.inv_hom_id] at w
    exact w.symm
  have add (S : CategoryTheory.ShortComplex (C)) (s : S.ShortExact) :
      d S.X₂ = d S.X₁ + d S.X₃ := by
    let := FusionCategory.projective 𝕜 S.X₃
    let t := s.splittingOfProjective
    unfold d
    rw [← trace_retract v S.f t.r t.f_r,← trace_retract v t.s S.g t.s_g,← map_add,
      ← LinearMap.add_comp]
    exact congrArg (fun a : S.X₂ ⟶ S.X₂ => LinearMap.trace 𝕜 _ (a.hom.hom ∘ₗ S.X₂.ρ v)) t.id.symm
  have mul (X Y : C) : d (X ⊗ Y) = d X * d Y := by
    let f := (HigherIndicator.character 𝕜 X.ρ).ofConv
    let g := (HigherIndicator.character 𝕜 Y.ρ).ofConv
    change (HigherIndicator.character 𝕜 (X ⊗ Y).ρ).ofConv v = _
    rw [tensor_character]
    refine (eval_leg f g v).symm.trans ?_
    exact (line Y _ (h v hv f)).trans (by rw [leg_counit]; rfl)
  have one : d (𝟙_ (C)) = 1 := by
    change LinearMap.trace 𝕜 𝕜 (counit (R := 𝕜) v • (1 : Module.End 𝕜 𝕜)) = _
    rw [norm,one_smul,LinearMap.trace_one,Module.finrank_self,Nat.cast_one]
  let χ := GrothendieckRing.lift d (fun e => iso e) add mul one
  refine ⟨χ.comp (grothendieckFusionEquiv 𝕜).symm.toRingHom,fun Y x hx => ?_⟩
  rw [← grothendieckFusionEquiv_of]
  simp only [RingHom.comp_apply,RingEquiv.toRingHom_eq_coe,RingEquiv.coe_toRingHom,
    RingEquiv.symm_apply_apply,χ,GrothendieckRing.lift_of]
  exact line Y x hx

end CatLib.HopfImage
