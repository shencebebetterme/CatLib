/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 16:54:27 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.SimpleEvaluation
public import CatLib.TensorCategory.Module.HopfBimoduleObject
public import CatLib.TensorCategory.Growth
public import CatLib.TensorCategory.Module.InternalHomDuality
public import CatLib.TensorCategory.Module.DualExactAction

/-! # Scalar components in the regular action -/

@[expose] public section
noncomputable section
namespace CatLib.ActionEnd.NaturalAction
open CategoryTheory MonoidalCategory MonoidalLeftAction Limits Category MonObj
open scoped MonoidalLeftAction Classical
open FiniteTensorCategory
set_option maxHeartbeats 1250000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

variable {k : Type*} [Field k] {C : Type*} [Category* C] [FiniteTensorCategory k C]
    {R : Mon C} (a b : NaturalAction R C)

/-- The functional obtained by acting on the tensor unit. -/
def atUnit : R.X ⟶ 𝟙_ C := (ρ_ R.X).inv ≫ a.act.app (𝟙_ C)

theorem atUnit_one : η[R.X] ≫ a.atUnit = 𝟙 _ := by
  have w : η[R.X] ▷ (𝟙_ C) ≫ a.act.app (𝟙_ C) = (λ_ (𝟙_ C)).hom := a.one _
  rw [atUnit,rightUnitor_inv_naturality_assoc,w]
  monoidal

theorem scalar_of_below {m : C} (s : b.Below a (𝟙_ C) m) :
    a.act.app m = b.atUnit ▷ m ≫ (λ_ m).hom := by
  have w : b.eval (𝟙 R.X - b.atUnit ≫ η[R.X]) (𝟙_ C) = 0 := by
    change (𝟙 R.X - b.atUnit ≫ η[R.X]) ▷ (𝟙_ C) ≫ b.act.app (𝟙_ C) = 0
    rw [show b.act.app (𝟙_ C) = (ρ_ R.X).hom ≫ b.atUnit by
      rw [atUnit,Iso.hom_inv_id_assoc]]
    rw [rightUnitor_naturality_assoc,Preadditive.sub_comp,id_comp,assoc,atUnit_one,comp_id,
      sub_self,comp_zero]
  have z := s _ _ w
  change (tensorRight m).map (𝟙 R.X - b.atUnit ≫ η[R.X]) ≫ a.act.app m = 0 at z
  rw [Functor.map_sub,CategoryTheory.Functor.map_id,Functor.map_comp,Preadditive.sub_comp,
    id_comp,assoc,sub_eq_zero] at z
  have e : η[R.X] ▷ m ≫ a.act.app m = (λ_ m).hom := a.one m
  exact z.trans (congrArg (b.atUnit ▷ m ≫ ·) e)

variable [IsAlgClosed k]

theorem invertible_of_scalar (d : a.Interpolates) (i : SimpleClass C)
    (p : R.X ⟶ 𝟙_ C) (s : a.act.app i.rep = p ▷ i.rep ≫ (λ_ i.rep).hom) :
    IsTensorInvertible i.rep := by
  let X := i.rep
  let h := ModuleInternalHom.regular X X
  let f := (a.toEnd h).hom
  have e : f = p ≫ h.identity := by
    apply h.homEquiv.injective
    have w : h.homEquiv f = a.act.app X := h.homEquiv.apply_symm_apply _
    rw [w,s]
    change p ⊵ₗ X ≫ (λₗ[C] X).hom = _
    have y : h.homEquiv (p ≫ h.identity) = (p ≫ h.identity) ⊵ₗ X ≫ h.eval := h.homEquiv_eq _
    rw [y,comp_actionHomLeft,assoc,h.identity_eval]
  let : Epi f := a.toEnd_epi d i h
  let : Epi h.identity := epi_of_epi_fac e.symm
  let : Simple (𝟙_ C) := RingCategory.simpleUnit k
  have nz : h.identity ≠ 0 := by
    intro z
    have t : (λ_ X).hom = 0 := by
      have l : h.identity ▷ X ≫ h.eval = (λ_ X).hom := h.identity_eval
      rw [← l,z,MonoidalPreadditive.zero_whiskerRight,zero_comp]
    apply id_nonzero X
    rw [← (λ_ X).inv_hom_id,t,comp_zero]
  let := mono_of_nonzero_from_simple nz
  let := isIso_of_mono_of_epi h.identity
  have t := fpDim_iso k (asIso h.identity)
  change fpDim k (𝟙_ C) = fpDim k (X ⊗ Xᘁ) at t
  rw [fpDim_unit,fpDim_tensor,fpDim_rightDual] at t
  apply invertible_of_fpDim_one k
  change fpDim k X = 1
  nlinarith [fpDim_nonneg k X]

/-- Transport the scalar representation at the unit through a second
universal action. Its matching simple object is tensor invertible. -/
theorem exists_scalar (x : a.DetectsZero) (y : b.DetectsZero)
    (d : a.Interpolates) (e : b.Interpolates) :
    ∃ m : C, IsTensorInvertible m ∧ a.act.app m = b.atUnit ▷ m ≫ (λ_ m).hom := by
  let := regularLinearModuleCategory k (C := C)
  let : Simple (𝟙_ C) := RingCategory.simpleUnit k
  let j := SimpleClass.of (𝟙_ C)
  obtain ⟨i,_,q⟩ := a.match_simple b x y e j
  have s : b.Below a (𝟙_ C) i.rep := by
    intro T f w
    apply q T f
    let u := SimpleClass.repOfIso (𝟙_ C)
    apply (cancel_mono u.hom).mp
    rw [zero_comp,← b.natural,w,comp_zero]
  have h := a.scalar_of_below b s
  exact ⟨i.rep,a.invertible_of_scalar (k := k) d i _ h,h⟩

end CatLib.ActionEnd.NaturalAction
