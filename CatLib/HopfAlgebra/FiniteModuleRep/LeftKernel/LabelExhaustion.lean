/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 16:23:14 +08:00
-/
module
public import CatLib.HopfAlgebra.FiniteModuleRep.FiniteRigid

public import CatLib.HopfAlgebra.FiniteModuleRep.LeftKernel.ClassCharacter
public import CatLib.HopfAlgebra.FiniteModuleRep.Block
public import CatLib.FusionRing.CharacterCompleteness

/-! # Exhaustion of the fusion characters by minimal normal left coideals -/

@[expose] public section
noncomputable section
namespace CatLib.LeftCoideal
open CategoryTheory Coalgebra FiniteModuleRep HopfAlgebra IntegralPairing QuantumDouble MonoidalCategory FusionCenter
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u
variable {𝕜 H : Type u} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [Ring H] [HopfAlgebra 𝕜 H] [FiniteDimensional 𝕜 H]
    [IsSemisimpleRing H] [Fintype (SimpleClass (FiniteModuleRep 𝕜 H))]
local notation "C" => FiniteModuleRep 𝕜 H
attribute [local instance] CatLib.FiniteModuleRep.finiteRigid
local instance labelExhaustionFusion : FusionCategory 𝕜 (C) := semisimpleFusion 𝕜 H
local notation "K" => fusionMatrixAlgebra («C» := FiniteModuleRep 𝕜 H) 𝕜
local notation "D" => Center (C)
attribute [local instance] FusionCenter.centerRigid
local instance labelExhaustionCenter : FusionCategory 𝕜 (D) := FusionCategory.center 𝕜 (C)
local notation "F" => QuantumDouble.fiber 𝕜 H
local notation "I" => SimpleClass (D)
local notation "R" => GrothendieckRing (C)

local notation "J" => SimpleClass (C)
local notation "b" => fusionClassBasis («C» := C) 𝕜
open HopfImage HigherIndicator

omit [Fintype (SimpleClass (FiniteModuleRep 𝕜 H))] in
theorem trace_onto (v : J → 𝕜) :
    ∃ x : H, ∀ j : J, LinearMap.trace 𝕜 _ (j.rep.ρ x) = v j := by
  obtain ⟨x,h⟩ := (simpleBlocks 𝕜 H).surjective
    (fun j => (v j / Module.finrank 𝕜 j.rep.V) • 1)
  refine ⟨x,fun j => ?_⟩
  have := fiber_nontrivial (Simple.not_isZero j.rep)
  have nz : (Module.finrank 𝕜 j.rep.V : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have e : j.rep.ρ x = (v j / Module.finrank 𝕜 j.rep.V) • 1 :=
    (LinearMap.ext (simpleBlocks_apply 𝕜 H x j)).symm.trans (congrFun h j)
  rw [e,map_smul,LinearMap.trace_one,smul_eq_mul,div_mul_cancel₀ _ nz]

theorem label_surjective (comm : IsMulCommutative (R)) (μ : K →+* 𝕜) :
    ∃ V : Submodule 𝕜 H, Minimal V ∧ Labels V μ := by
  let := SimpleClass.fintype 𝕜 (D)
  let T : Set ((K) →+* 𝕜) := {ν | ∃ V : Submodule 𝕜 H, Minimal V ∧ Labels V ν}
  let row (ν : K →+* 𝕜) (j : J) := ν ((b) j)
  by_contra h
  have ind : LinearIndependent 𝕜 row :=
    by
      let extend : (J → 𝕜) →ₗ[𝕜] ((K) → 𝕜) := {
        toFun := fun v a => ∑ j, ((b).repr a j : 𝕜) * v j
        map_add' := by intro v w; funext a; simp [mul_add,Finset.sum_add_distrib]
        map_smul' := by intro c v; funext a; simp [Finset.mul_sum,mul_left_comm] }
      apply LinearIndependent.of_comp extend
      let u (ν : K →+* 𝕜) := ν.toMonoidHom
      have inj : Function.Injective u := fun i j eq =>
        RingHom.ext fun a => DFunLike.congr_fun eq a
      have recover : extend ∘ row = (fun ν => (u ν : (K) → 𝕜)) := by
        funext ν a
        change ∑ j, ((b).repr a j : 𝕜) * ν ((b) j) = ν a
        conv_rhs => rw [← (b).sum_repr a,map_sum]
        simp [zsmul_eq_mul]
      rw [recover]
      exact (linearIndependent_monoidHom (K) 𝕜).comp u inj
  apply ind.notMem_span_image (s := T) (x := μ) h
  obtain ⟨x,hx⟩ := trace_onto (H := H) (row μ)
  have all : Normal (⊤ : Submodule 𝕜 H) := ⟨fun _ _ _ => trivial,fun _ _ _ => trivial⟩
  obtain ⟨y,e,t⟩ := decompose comm all x trivial
  let traceRow (a : H) (j : J) := LinearMap.trace 𝕜 _ (j.rep.ρ a)
  have eq : row μ = ∑ i, traceRow (y i) := by
    funext j
    rw [← hx,← e,map_sum,map_sum,Finset.sum_apply]
  rw [eq]
  apply Submodule.sum_mem
  intro i _
  by_cases nz : y i = 0
  · simp [nz,traceRow]
    exact Submodule.zero_mem _
  have m := piece_minimal i (fun w => nz ((Submodule.mem_bot 𝕜).mp (w ▸ (t i).1)))
  obtain ⟨ν,s⟩ := m.label comm
  have eq' : traceRow (y i) = counit («R» := 𝕜) (y i) • row ν := by
    funext j
    simpa only [traceRow,row,fusionObjectClass_rep,Pi.smul_apply,smul_eq_mul]
      using s j.rep _ (t i).1
  rw [eq']
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨ν,⟨piece i,m,s⟩,rfl⟩)

omit [CharZero 𝕜] in
theorem label_unique {V : Submodule 𝕜 H} (h : Minimal V)
    {μ ν : K →+* 𝕜} (p : Labels V μ) (q : Labels V ν) : μ = ν := by
  obtain ⟨v,hv,e⟩ := h.1.stable.exists_normalized h.2.1
  have w : μ.toIntLinearMap = ν.toIntLinearMap := by
    apply (b).ext
    intro j
    have t := (p j.rep _ hv).symm.trans (q j.rep _ hv)
    rw [e,one_mul,one_mul,fusionObjectClass_rep] at t
    exact t
  exact RingHom.ext fun a => DFunLike.congr_fun w a

local notation "Λ₀" => HigherIndicator.integral 𝕜 H

theorem normalized_central {V : Submodule 𝕜 H} (h : Minimal V)
    {μ : K →+* 𝕜} (p : Labels V μ) :
    ∃ x ∈ V, x ≠ (0 : H) ∧ ∀ j : J,
      j.rep.ρ x = (μ ((b) j) / Module.finrank 𝕜 j.rep.V) • 1 := by
  obtain ⟨v,hv,e⟩ := h.1.stable.exists_normalized h.2.1
  let x := adjointAverage (ℛ 𝕜 (Λ₀)) v
  have norm : counit («R» := 𝕜) (Λ₀) = 1 := integral_norm 𝕜 H
  have val (Y : C) : LinearMap.trace 𝕜 _ (Y.ρ x) = μ (fusionObjectClass 𝕜 Y) := by
    unfold x
    rw [adjoint_trace,norm,p _ v hv,e,one_mul,one_mul]
  refine ⟨x,h.1.adjoint _ hv (Λ₀),?_,fun j => ?_⟩
  · intro n
    have u := val (𝟙_ (C))
    rw [n,map_zero,map_zero,← grothendieckFusionEquiv_of,GrothendieckRing.of_unit,
      map_one,map_one] at u
    exact zero_ne_one u
  have central (a : H) : a * x = x * a :=
    average_central (ℛ 𝕜 (Λ₀)) (integral_mem 𝕜 H) v a
  let f : j.rep ⟶ j.rep := ⟨ModuleCat.ofHom (j.rep.ρ x),fun a y => by
    have w := congrArg j.rep.ρ (central a).symm
    rw [map_mul,map_mul] at w
    exact DFunLike.congr_fun w y⟩
  obtain ⟨c,hc⟩ := endomorphism_simple_eq_smul_id 𝕜 f
  have r : j.rep.ρ x = c • 1 := congrArg (fun u : j.rep ⟶ j.rep => u.hom.hom) hc.symm
  have := fiber_nontrivial (Simple.not_isZero j.rep)
  have nz : (Module.finrank 𝕜 j.rep.V : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have t := val j.rep
  rw [r,map_smul,LinearMap.trace_one,smul_eq_mul,fusionObjectClass_rep] at t
  rw [r,← t,mul_div_cancel_right₀ _ nz]

/-- Averaging a normalized element in a simple summand recovers a central
element determined by its trace on each simple block. -/
theorem label_injective {V W : Submodule 𝕜 H} (h : Minimal V) (k : Minimal W)
    {μ : K →+* 𝕜} (p : Labels V μ) (q : Labels W μ) : V = W := by
  obtain ⟨x,hx,nx,ex⟩ := normalized_central h p
  obtain ⟨y,hy,_,ey⟩ := normalized_central k q
  have e : x = y := by
    apply (simpleBlocks 𝕜 H).injective
    funext j
    apply LinearMap.ext
    intro z
    rw [simpleBlocks_apply,simpleBlocks_apply,ex,ey]
  have n : V ⊓ W ≠ ⊥ := by
    intro bot
    exact nx ((Submodule.mem_bot 𝕜).mp (bot ▸ (show x ∈ V ⊓ W from ⟨hx,e.symm ▸ hy⟩)))
  have a : Normal (V ⊓ W) :=
    ⟨fun v hv f => ⟨h.1.stable v hv.1 f,k.1.stable v hv.2 f⟩,
      fun v hv r => ⟨h.1.adjoint v hv.1 r,k.1.adjoint v hv.2 r⟩⟩
  exact (h.2.2 _ a n inf_le_left).symm.trans (k.2.2 _ a n inf_le_right)

/-- Character labels of simple double submodules, with no choice of a
decomposition of H. -/
def labelsEquiv (comm : IsMulCommutative (R)) :
    {V : Submodule 𝕜 H // Minimal V} ≃ ((K) →+* 𝕜) where
  toFun V := (V.property.label comm).choose
  invFun μ := ⟨(label_surjective comm μ).choose,(label_surjective comm μ).choose_spec.1⟩
  left_inv V := Subtype.ext (label_injective (label_surjective comm (V.property.label comm).choose).choose_spec.1 V.property
    (label_surjective comm _).choose_spec.2 (V.property.label comm).choose_spec)
  right_inv μ := label_unique (label_surjective comm μ).choose_spec.1
    ((label_surjective comm μ).choose_spec.1.label comm).choose_spec
    (label_surjective comm μ).choose_spec.2

theorem labelsEquiv_spec (comm : IsMulCommutative (R)) (V : {V : Submodule 𝕜 H // Minimal V}) :
    Labels V.val (labelsEquiv comm V) := (V.property.label comm).choose_spec

/-- Burciu, Theorem 5.5. The character kernel consists precisely of labels
of minimal normal left coideals contained in the left kernel. -/
theorem character_kernel (comm : IsMulCommutative (R)) (X : C) (μ : K →+* 𝕜) :
    μ (fusionObjectClass 𝕜 X) = Module.finrank 𝕜 X.V ↔
      ∃ V : {V : Submodule 𝕜 H // Minimal V},
        V.val ≤ (leftKernel X).toSubmodule ∧ labelsEquiv comm V = μ := by
  obtain ⟨V,rfl⟩ := (labelsEquiv comm).surjective μ
  refine (kernel_iff X V.property.1.stable V.property.2.1 (labelsEquiv_spec comm V)).trans ?_
  exact ⟨fun h => ⟨V,h,rfl⟩,fun ⟨W,h,e⟩ => (labelsEquiv comm).injective e ▸ h⟩

/-- With complex character values the dimension test has its usual
spectral form. The same complex realization works for all modules. -/
theorem character_kernel_complex (comm : IsMulCommutative (R)) (μ : K →+* 𝕜) :
    ∃ χ : K →+* ℂ, ∀ X : C,
      χ (fusionObjectClass 𝕜 X) = (fusionFPDim 𝕜 X : ℂ) ↔
        ∃ V : {V : Submodule 𝕜 H // Minimal V},
          V.val ≤ (leftKernel X).toSubmodule ∧ labelsEquiv comm V = μ := by
  let : Module.Finite ℤ (K) := Module.Finite.of_basis (b)
  obtain ⟨χ,h⟩ := complex_values μ
  refine ⟨χ,fun X => ?_⟩
  rw [fusionFPDim_eq_finrank_of_tensorFunctor (FiniteModuleRep.forget 𝕜 H)
    (fun Y => Y.finite),Complex.ofReal_natCast,h]
  exact character_kernel comm X μ

end CatLib.LeftCoideal
