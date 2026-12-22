/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 05:49:27 +08:00
-/
module

public import CatLib.Topology.LensSpace.Surgery
public import CatLib.Topology.LensSpace.Sphere

/-! # The marked unknot exterior in the unit three-sphere -/

@[expose] public section
noncomputable section
namespace CatLib.LensSpace.Geometry
open Metric Set Topology
open scoped Classical


/-- The standard circle, with its normal disk in the second coordinate. -/
def unknot (a : Circle) : ThreeSphere := ⟨(a,0),by simp⟩

def scale (z : Disk) := Real.sqrt (‖z.val‖^2 + 1)

lemma scale_pos (z : Disk) : 0 < scale z := by unfold scale; positivity

def chartS (p : Solid) : ThreeSphere :=
  ⟨(p.1.val / (scale p.1 : ℂ),p.2.val / (scale p.1 : ℂ)),by
    have h := scale_pos p.1
    simp only [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h,Circle.norm_coe,div_pow]
    rw [← add_div,one_pow,scale,Real.sq_sqrt (by positivity),div_self (by positivity)]⟩

def exchange (x : ThreeSphere) : ThreeSphere :=
  ⟨x.val.swap,by simpa [add_comm] using x.property⟩

theorem involutive_exchange : Function.Involutive exchange := fun _ => rfl

theorem chartS_norm (p : Solid) :
    ‖(chartS p).val.2‖ = 1 / scale p.1 := by
  simp [chartS,abs_of_pos (scale_pos _)]

theorem chartS_inj : Function.Injective chartS := by
  intro p q e
  have h := congrArg (fun x : ThreeSphere => ‖x.val.2‖) e
  simp only [chartS_norm,one_div,inv_inj] at h
  have nz := Complex.ofReal_ne_zero.mpr (scale_pos q.1).ne'
  simp only [Subtype.ext_iff,chartS,h,Prod.mk.injEq,div_left_inj' nz] at e
  exact Prod.ext (Subtype.ext e.1) (Circle.ext e.2)

theorem chartS_cont : Continuous chartS := by
  have nz (p : Solid) : (scale p.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (scale_pos _).ne'
  unfold chartS
  apply Continuous.subtype_mk
  exact Continuous.prodMk (Continuous.div₀ (by fun_prop) (by unfold scale; fun_prop) nz)
    (Continuous.div₀ (by fun_prop) (by unfold scale; fun_prop) nz)

def outsideK : Solid ↪ ThreeSphere := ⟨chartS,chartS_inj⟩
def tube : Solid ↪ ThreeSphere := ⟨exchange ∘ chartS,involutive_exchange.injective.comp chartS_inj⟩

theorem tube_core (a : Circle) : tube (⟨0,by simp⟩,a) = unknot a := by
  apply Subtype.ext
  simp [tube,exchange,chartS,scale,unknot]

theorem chartS_range (x : ThreeSphere) :
    x ∈ range outsideK ↔ ‖x.val.1‖ ≤ ‖x.val.2‖ := by
  constructor
  · rintro ⟨p,rfl⟩
    change ‖(chartS p).val.1‖ ≤ ‖(chartS p).val.2‖
    rw [chartS_norm]
    simp only [chartS,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (scale_pos _)]
    exact div_le_div_of_nonneg_right (mem_closedBall_zero_iff.mp p.1.property) (scale_pos _).le
  intro h
  have pos : 0 < ‖x.val.2‖ := by nlinarith [x.property,norm_nonneg x.val.1]
  let z : Disk := ⟨x.val.1 / (‖x.val.2‖ : ℂ),mem_closedBall_zero_iff.mpr (by
    simpa [div_le_one pos] using h)⟩
  let t : Circle := ⟨x.val.2 / (‖x.val.2‖ : ℂ),mem_sphere_zero_iff_norm.mpr
    (by simp [pos.ne'])⟩
  have s : scale z = ‖x.val.2‖⁻¹ := by
    unfold scale
    have v : ‖z.val‖ ^ 2 + 1 = (‖x.val.2‖⁻¹)^2 := by
      simp only [z,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_norm]
      field_simp
      linarith [x.property]
    rw [v,Real.sqrt_sq (by positivity)]
  refine ⟨(z,t),Subtype.ext ?_⟩
  have nz := Complex.ofReal_ne_zero.mpr pos.ne'
  simp [outsideK,chartS,s,z,t,nz]

theorem tube_range (x : ThreeSphere) :
    x ∈ range tube ↔ ‖x.val.2‖ ≤ ‖x.val.1‖ := by
  change _ ↔ ‖(exchange x).val.1‖ ≤ ‖(exchange x).val.2‖
  rw [← chartS_range]
  exact exists_congr fun p => involutive_exchange.eq_iff

theorem continuous_tube : Continuous tube := by
  have c : Continuous exchange := by unfold exchange; fun_prop
  exact c.comp chartS_cont

theorem unknot_quotient : IsQuotientMap (Sum.elim outsideK tube) := by
  have c : Continuous (Sum.elim outsideK tube) := by
    rw [continuous_sum_dom]
    exact ⟨chartS_cont,continuous_tube⟩
  refine c.isClosedMap.isQuotientMap c ?_
  intro x
  rcases le_total ‖x.val.1‖ ‖x.val.2‖ with h|h
  · obtain ⟨p,rfl⟩ := (chartS_range x).mpr h
    exact ⟨.inl p,rfl⟩
  obtain ⟨q,rfl⟩ := (tube_range x).mpr h
  exact ⟨.inr q,rfl⟩

/-- The exterior disk bounds the zero longitude. The tube disk is
the meridian, with the first coordinate of the core held fixed. -/
theorem marking (a t : Circle) : outsideK (rim a,t) = tube (rim t,a) := by
  apply Subtype.ext
  simp [outsideK,tube,chartS,exchange,rim,scale]

theorem seam_sphere (p q : Solid) :
    outsideK p = tube q ↔ ∃ a : Circle, p.1 = rim a ∧ q = (rim p.2,a) := by
  constructor
  · intro e
    have h := (tube_range (outsideK p)).mp ⟨q,e.symm⟩
    change ‖(chartS p).val.2‖ ≤ ‖(chartS p).val.1‖ at h
    rw [chartS_norm] at h
    simp only [chartS,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (scale_pos _),
      div_le_div_iff_of_pos_right (scale_pos _)] at h
    let a : Circle := ⟨p.1.val,mem_sphere_zero_iff_norm.mpr
      (le_antisymm (mem_closedBall_zero_iff.mp p.1.property) h)⟩
    have eq := tube.injective (e.symm.trans (marking a p.2))
    exact ⟨a,rfl,eq⟩
  rintro ⟨a,h,rfl⟩
  exact (congrArg outsideK (show p = (rim a,p.2) from Prod.ext h rfl)).trans (marking a p.2)

/-- With the unknot embedded in the three-sphere, identify the actual
points of the old tube boundary receiving the new filling meridian. -/
theorem slope (n : ℕ) (p q : Solid) :
    exterior n p = filling n q ↔
      ∃ a : Circle, q.1 = rim a ∧ outsideK p = tube (rim (a^n / q.2),a) := by
  rw [glue]
  exact exists_congr fun a => by rw [← marking, outsideK.injective.eq_iff, and_comm]

end CatLib.LensSpace.Geometry
