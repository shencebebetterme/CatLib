/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 11:56:00 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.SubgroupAlgebraCoefficients
public import CatLib.TensorCategory.Module.RegularAlgebraModule
public import CatLib.FusionCategory.AlgebraModuleAction
public import CatLib.Models.GradedVec.TwistedFusion

/-! # The regular graded module over a twisted subgroup algebra

Any nonzero homogeneous vector in k_ψ[H] generates it as a graded right
module. Indeed e_a e_{a⁻¹t} is a nonzero multiple of e_t for every t ∈ H.
-/

@[expose] public section
noncomputable section
namespace CatLib.GradedVec.SubgroupAlgebra
open CategoryTheory MonoidalCategory Limits
open scoped Classical
universe u
variable {k G : Type u} [Field k] [Group G] (H : Subgroup G) (finite : (H : Set G).Finite)
attribute [local instance] diagramConvolution diagramConvolutionPreadditive diagramConvolutionLinear
local notation "D" => Discrete G ⥤ ModuleCat k
local notation "Vₕ" => ObjectProperty.FullSubcategory.obj (supportedLines k (H : Set G) finite)
variable (ψ : H → H → kˣ)

/-- A nonzero map of graded spaces into k[H] has a nonzero coefficient at some a ∈ H. -/
theorem exists_nonzero_coordinate {X : D} (f : X ⟶ Vₕ) (hf : f ≠ 0) :
    ∃ (a : H) (x : X.obj ⟨a.val⟩), f.app ⟨a.val⟩ x ⟨a.property⟩ ≠ 0 := by
  by_contra! h
  apply hf
  apply NatTrans.ext
  funext ⟨a⟩
  apply ModuleCat.hom_ext
  ext x
  funext v
  exact h ⟨a,v.down⟩ x

/-- Right-linearity propagates a nonzero coefficient to every fibre in H. -/
theorem surjective_of_right_linear {X : D} (act : X ⊗ Vₕ ⟶ X) (f : X ⟶ Vₕ) (hf : f ≠ 0)
    (comm : f ▷ Vₕ ≫ multiplication H finite ψ = act ≫ f) (t : G) :
    Function.Surjective (f.app ⟨t⟩) := by
  intro y
  by_cases ht : t ∈ H
  · obtain ⟨a, x, hx⟩ := exists_nonzero_coordinate H finite f hf
    let b : H := a⁻¹ * ⟨t,ht⟩
    have ab : a.val * b.val = t := by simp [b]
    let v := pureTensor X Vₕ ab x (basisVector H finite b)
    let w := act.app ⟨t⟩ v
    let c := (ψ a b : k) * f.app ⟨a.val⟩ x ⟨a.property⟩
    have hc : c ≠ 0 := mul_ne_zero (ψ a b).ne_zero hx
    have elem := congrArg (fun m : X ⊗ Vₕ ⟶ Vₕ => m.app ⟨t⟩ v ⟨ht⟩) comm
    change (multiplication H finite ψ).app _ ((f ▷ Vₕ).app _ v) _ = f.app _ w _ at elem
    simp only [v, whiskerRight_pureTensor] at elem
    rw [multiplication_apply H finite ψ a.property b.property] at elem
    have hw : f.app ⟨t⟩ w ⟨ht⟩ = c := by simpa [c, basisVector] using elem.symm
    refine ⟨(y ⟨ht⟩ / c) • w, ?_⟩
    rw [map_smul]
    funext p
    change (y ⟨ht⟩ / c) * (f.app ⟨t⟩ w ⟨ht⟩) = y ⟨ht⟩
    rw [hw, div_mul_cancel₀ _ hc]
  · exact ⟨0, (map_zero _).trans (off_zero H finite ht y).symm⟩

variable {ω : G → G → G → kˣ} (hω : IsAssociatorCocycle ω)
  (hψ : IsSubgroupAlgebraCochain ω H ψ)
local notation "T" => TwistedGradedVec ω hω
local notation "A" => algebra H finite ψ hψ hω
local notation "R" => RightModules.regular (Mon.X (algebra H finite ψ hψ hω))

/-- The regular graded right module k_ψ[H] is simple. Every nonzero homogeneous
right ideal contains e_t in every supporting degree t. -/
theorem simple_regular : Simple R := by
  constructor
  intro M f mono
  constructor
  · intro hf hz
    have iz := IsZero.of_epi_eq_zero f hz
    have idz := congrArg (fun m : R ⟶ R => m.f.hom.app ⟨(1 : G)⟩ (basisVector H finite 1) ⟨H.one_mem⟩)
      ((IsZero.iff_id_eq_zero R).mp iz)
    exact one_ne_zero (show (1 : k) = 0 from idz)
  · intro hf
    have nz : f.f.hom ≠ 0 := fun z => hf (Monad.Algebra.Hom.ext (ObjectProperty.hom_ext (IsFinite k G) z))
    have comm := congrArg (fun p : M.A ⊗ (A).X ⟶ (A).X => p.hom) (RightModules.hom_comm (A).X f)
    have surj := surjective_of_right_linear H finite ψ M.a.hom f.f.hom nz comm
    have (g : Discrete G) : Epi (f.f.hom.app g) := (ModuleCat.epi_iff_surjective _).mpr (surj g.as)
    have epi : Epi f.f := (IsFinite k G).ι.epi_of_epi_map (NatTrans.epi_of_epi_app f.f.hom)
    have : Epi f := (rightModuleMonad (A).X).forget.epi_of_epi_map epi
    exact isIso_of_mono_of_epi f

end CatLib.GradedVec.SubgroupAlgebra
