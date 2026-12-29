/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:27:06 +08:00
-/
module

public import CatLib.Classification.RankFive.Involution.Products
public import CatLib.FusionCategory.FusionCategoryIntegrality
public import CatLib.FusionCategory.Dimension.IntegralSubcategory
public import CatLib.Models.RankFive.Tables

/-!
# The two strictly weakly integral rules with a moving pair

For a weakly integral category, every constituent of a square has
integral dimension. Applied to the mixed involution this gives the two
possibilities according to duality. Compare S. Palcoux,
*Grothendieck rings of complex fusion categories: rank 5*,
hexagon:2611.00986v3, §9.1, pp. 17–18.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open CategoryTheory MonoidalCategory FusionTable
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    (wi : IsWeaklyIntegralFusion (C := C) ℂ) (ni : ¬ IsIntegralFusion (C := C) ℂ)

include wi in
/-- In a weakly integral category all simple constituents of a product
of two equidimensional simples have integral dimensions. -/
theorem integral_of_equal_dimensions {i j k : SimpleClass C}
    (eq : fusionFPDim ℂ i.rep = fusionFPDim ℂ j.rep)
    (pos : categoryRule ℂ C i j k ≠ 0) : (integralClasses ℂ C).mem k := by
  obtain ⟨n,_,hn⟩ := wi.simple_fpDim_sqrt ℂ i.rep
  refine integral_fpDim_constituent ℂ (X := i.rep ⊗ j.rep) ⟨(n : ℤ),?_⟩ k pos
  rw [fusionFPDim_tensor,← eq,← sq,hn,Real.sq_sqrt (by positivity),Int.cast_natCast]

namespace InvolutionOrbit
variable (o : InvolutionOrbit C)
set_option quotPrecheck false
local notation "J" => integralClasses ℂ C
local notation "L" => o.label

theorem integral (x : (J).mem ((L) 3)) (z : (J).mem ((L) 2)) :
    IsIntegralFusion (C := C) ℂ := by
  intro T
  apply (integralClasses_iff ℂ T).mp
  intro i _
  obtain ⟨j,rfl⟩ := (L).surjective i
  fin_cases j
  · change (J).mem ((L) 0)
    rw [o.unit]; exact (J).unit
  · change (J).mem ((L) 1)
    exact ⟨1,by rw [fusionFPDim_rep_of_invertible ℂ _ o.point,Int.cast_one]⟩
  · exact z
  · exact x
  · obtain ⟨n,hn⟩ := x
    exact ⟨n,o.swap_dimension.trans hn⟩

include wi in
private theorem square (i j : Fin 5) (nz : o.parameters.table i i j ≠ 0) :
    (J).mem ((L) j) := by
  rw [← o.eq_table] at nz
  exact integral_of_equal_dimensions wi (i := (L) i) (j := (L) i) rfl nz

include wi ni in
/-- The exterior pair consists of the two nonintegral objects. -/
theorem exterior : ¬ (J).mem ((L) 3) := by
  rintro ⟨b,hb⟩
  let p := o.parameters
  have m : p.m = 0 := by
    by_contra hz
    exact ni (o.integral ⟨b,hb⟩ (o.square wi 3 2 hz))
  have h : (b : ℝ) ^ 2 = 1 + (p.n : ℝ) * b := by
    have q := o.products.xx
    change o.w ^ 2 = 1 + (p.n : ℝ) * o.w + p.m * o.z at q
    rw [m,Nat.cast_zero,zero_mul,add_zero] at q
    rw [← hb]
    exact q
  have q : b ^ 2 = 1 + (p.n : ℤ) * b := by exact_mod_cast h
  have gt : (1 : ℤ) < b := by
    have h' := o.moving_large
    rw [hb] at h'
    exact_mod_cast h'
  have eq : b = 1 := Int.eq_one_of_dvd_one (by omega) ⟨b-p.n,by nlinarith⟩
  omega

include wi ni in
/-- Only the duality of the exterior labels is left undetermined. -/
theorem weak_parameters :
    let p := o.parameters
    p.a = 0 ∧ p.b = 0 ∧ p.m = 1 ∧ p.r = 0 ∧ p.l = 1 := by
  let p := o.parameters
  have out := o.exterior wi ni
  have a : p.a = 0 := Classical.byContradiction fun hn => out (o.square wi 3 3 hn)
  have b : p.b = 0 := by
    by_contra hn
    obtain ⟨n,hn'⟩ := o.square wi 3 4 hn
    exact out ⟨n,o.swap_dimension.symm.trans hn'⟩
  have r : p.r = 0 := Classical.byContradiction fun hn => out (o.square wi 2 3 hn)
  have q := p.balance o.table_laws
  rw [r,mul_zero,zero_pow (by decide : 2 ≠ 0),add_zero,add_zero] at q
  have m : p.m = 1 := Nat.eq_one_of_dvd_one <| by
    have h : p.m ∣ 1 + p.m * p.l := by
      rw [← q]
      exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0)) _
    exact (Nat.dvd_add_iff_left (dvd_mul_right _ _)).mpr h
  rw [m] at q
  exact ⟨a,b,m,r,by change p.l = 1; omega⟩

private theorem recognize (p : Parameters)
    (h : p.a = 0 ∧ p.b = 0 ∧ p.m = 1 ∧ p.r = 0 ∧ p.l = 1) :
    Relabels p.table (table .su2Level4) ∨ Relabels p.table (table .lpr12) := by
  rcases p with ⟨a,b,m,r,l,s,q⟩
  change a = 0 ∧ b = 0 ∧ m = 1 ∧ r = 0 ∧ l = 1 at h
  rcases h with ⟨rfl,rfl,rfl,rfl,rfl⟩
  rw [show q = (fun _ => rfl) from Subsingleton.elim _ _]
  cases s
  · left
    exact ⟨(Equiv.swap 1 3).trans (Equiv.swap 3 4),by decide +kernel⟩
  · right
    exact ⟨(Equiv.swap 2 3).trans (Equiv.swap 3 4),by decide +kernel⟩

include wi ni o in
theorem weak_rule :
    Relabels (categoryRule ℂ C) (table .su2Level4) ∨
    Relabels (categoryRule ℂ C) (table .lpr12) := by
  exact (recognize _ (o.weak_parameters wi ni)).imp
    o.relabels.trans o.relabels.trans

end InvolutionOrbit
end CatLib.RankFive
