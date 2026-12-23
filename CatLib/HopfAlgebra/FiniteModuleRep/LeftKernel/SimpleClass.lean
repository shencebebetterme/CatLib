/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 16:17:05 +08:00
-/
module

public import CatLib.HopfAlgebra.FiniteModuleRep.LeftKernel.ClassMap
public import CatLib.HopfAlgebra.FiniteModuleRep.LeftKernel.CharacterTest
public import CatLib.HopfAlgebra.Exponent.InvolutivePivot
public import CatLib.FusionCategory.Center.MultiplicityFree
public import CatLib.FusionCategory.Center.AdjunctionMultiplicities

/-! # Minimal normal left coideals from simple objects in the center -/

@[expose] public section
noncomputable section
namespace CatLib.LeftCoideal
open CategoryTheory Coalgebra FiniteModuleRep HopfAlgebra IntegralPairing QuantumDouble MonoidalCategory FusionCenter
open scoped Classical TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {H : Type} [Ring H] [HopfAlgebra ℂ H] [FiniteDimensional ℂ H]
    [IsSemisimpleRing H]
local notation "C" => FiniteModuleRep ℂ H
local instance : RigidCategory (C) := rigidCategory (finite_antipode_bijective ℂ H)
local instance : FusionCategory ℂ (C) := semisimpleFusion ℂ H
local notation "K" => fusionMatrixAlgebra («C» := FiniteModuleRep ℂ H) ℂ
local notation "D" => Center (C)
attribute [local instance] FusionCenter.centerRigid
local instance : FusionCategory ℂ (D) := FusionCategory.center ℂ (C)
local notation "F" => QuantumDouble.fiber ℂ H
local notation "I" => SimpleClass (D)
local notation "R" => GrothendieckRing (C)

theorem double_component (i : I) (t : i.rep.1.V →ₗ[ℂ] i.rep.1.V) :
    ∃ d : reconstructed ℂ H, (d.asHom.app i.rep).hom = t := by
  let e := Semisimple.componentsLinearEquiv ℂ (split_of_isAlgClosed (D) ℂ)
    (IsMultifusionCategory.semisimple (k := ℂ)) (F) (F)
  let v : ∀ j : I, (F).obj j.rep ⟶ (F).obj j.rep :=
    Function.update (fun _ => 0) i (ModuleCat.ofHom t)
  refine ⟨CategoryTheory.End.of (e.symm v),?_⟩
  have h : (e.symm v).app i.rep = v i := congrFun (e.apply_symm_apply v) i
  rw [show v i = ModuleCat.ofHom t from Function.update_self ..] at h
  exact congrArg ModuleCat.Hom.hom h

theorem contains_class (i : I) (p : i.rep.1 ⟶ 𝟙_ (C)) {V : Submodule ℂ H}
    (h : Normal V) {z : i.rep.1.V} (nz : z ≠ 0) (hz : classMap p z ∈ V) :
    LinearMap.range (classMap p) ≤ V := by
  rintro _ ⟨y,rfl⟩
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one ℂ nz
  obtain ⟨d,hd⟩ := double_component i (f.smulRight y)
  have e := h.double p hz d
  rw [hd] at e
  change classMap p (f z • y) ∈ V at e
  rwa [hf,one_smul] at e

theorem classMap_minimal (i : I) {p : i.rep.1 ⟶ 𝟙_ (C)} (np : p ≠ 0) :
    Minimal (LinearMap.range (classMap p)) := by
  refine ⟨classMap_normal p,fun e => np ?_,?_⟩
  · have w := LinearMap.range_eq_bot.mp e
    apply hom_ext
    apply ModuleCat.hom_ext
    refine LinearMap.ext fun x => ?_
    have a := classMap_counit p x
    rw [w,LinearMap.zero_apply,map_zero] at a
    exact a.symm
  intro V h n le
  obtain ⟨x,hx,nx⟩ := Submodule.exists_mem_ne_zero_of_ne_bot n
  obtain ⟨z,rfl⟩ := le hx
  exact le.antisymm (contains_class i p h (fun e => nx (by rw [e,map_zero])) hx)

variable [Fintype (SimpleClass (FiniteModuleRep ℂ H))]

theorem multiplicity_one (comm : IsMulCommutative (R)) (i : I)
    {p : i.rep.1 ⟶ 𝟙_ (C)} (np : p ≠ 0) (q : i.rep.1 ⟶ 𝟙_ (C)) :
    ∃ c : ℂ, c • p = q := by
  have m := (InducedUnit.commutative_iff_multiplicity_free
    (HopfExponent.pivot ℂ H (antipode_sq_eq_one ℂ H))).mp comm i
  let adj := adjointHomLinearEquiv ℂ (inductionAdjunction («C» := C) ℂ).2 i.rep (𝟙_ (C))
  have b : Module.finrank ℂ (i.rep.1 ⟶ 𝟙_ (C)) ≤ 1 :=
    adj.finrank_eq.symm.trans_le m
  exact (finrank_eq_one_iff_of_nonzero' p np).mp
    (b.antisymm (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨p,np⟩)) q

def functional (i : I) : i.rep.1 ⟶ 𝟙_ (C) :=
  if h : ∃ p : i.rep.1 ⟶ 𝟙_ (C), p ≠ 0 then h.choose else 0

def piece (i : I) := LinearMap.range (classMap (functional i))

omit [Fintype (SimpleClass (FiniteModuleRep ℂ H))] in
theorem piece_minimal (i : I) (h : piece i ≠ ⊥) : Minimal (piece i) := by
  apply classMap_minimal
  intro e
  apply h
  unfold piece
  rw [e,LinearMap.range_eq_bot]
  ext x
  rw [classMap,LinearMap.comp_apply]
  generalize coaction ℂ H i.rep x = t
  induction t with
  | tmul a b => exact zero_smul ℂ _
  | add a b ha hb => rw [map_add,ha,hb]; exact zero_add _

theorem classMap_mem (comm : IsMulCommutative (R)) (i : I) (q : i.rep.1 ⟶ 𝟙_ (C))
    (z : i.rep.1.V) : classMap q z ∈ piece i := by
  have span : ∃ c : ℂ, c • functional i = q := by
    by_cases h : ∃ p : i.rep.1 ⟶ 𝟙_ (C), p ≠ 0
    · exact multiplicity_one comm i (by rw [functional,dite_eq_left h]; exact h.choose_spec) q
    exact ⟨0,(zero_smul _ _).trans (by by_contra e; exact h ⟨q,Ne.symm e⟩)⟩
  obtain ⟨c,rfl⟩ := span
  refine ⟨c • z,?_⟩
  rw [map_smul,classMap,classMap,LinearMap.comp_apply,LinearMap.comp_apply]
  generalize coaction ℂ H i.rep z = t
  induction t with
  | tmul a b =>
    rw [contraction_tmul,contraction_tmul,smul_smul]
    rfl
  | add a b ha hb => simp only [map_add,smul_add,ha,hb]

end CatLib.LeftCoideal
