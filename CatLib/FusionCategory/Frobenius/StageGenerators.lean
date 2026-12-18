/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:55:31 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrbitDegree
public import CatLib.FusionCategory.Frobenius.QuadraticTower

/-! # Integral dimension ratios from local tests inside a stage -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
local notation "N" => fusionMultiplicity ℂ
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
open Module
namespace OrbitDegree
local notation "d" => IntrinsicSphericalization.simpleDimension C
local notation "T" => BasedRingData.upperCentralSeries (fusionBasedRingData (C := C) ℂ)
variable {n : ℕ} {x y z a b : SimpleClass C} {U W : Set (SimpleClass C)}
open IntrinsicSphericalization
variable (p : PivotalStructure C) (hs : p.IsSpherical)
local notation "δ" => fun i : SimpleClass C => pivotalDimension ℂ p (SimpleClass.rep i)

include hs in
theorem ratio_of_unit (S : ClosedSimpleClasses ℂ C)
    (hy : y ∈ orbit (B) S.mem x) (unit : IsIntegral ℤ (OrbitProjector.entry p S x x)⁻¹) :
    IsIntegral ℤ (d y / d x) := by
  obtain ⟨c,nc,h⟩ := PrimeOrbit.projector_factor p hs S x
  have num : IsIntegral ℤ (OrbitProjector.entry p S x y) :=
    IsIntegral.sum _ fun i _ => (isIntegral_natCast _).mul (pivotalDimension_isIntegral ℂ p _)
  have r := num.mul unit
  rw [← div_eq_mul_inv,h y hy,h x (self_mem (B) (fusionBasedRingData_isFusion ℂ).2
    (closed_labels S) x),mul_div_mul_left _ _ nc] at r
  change IsIntegral ℤ (pivotalDimension ℂ p y.rep / pivotalDimension ℂ p x.rep) at r
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (pivotal_square p hs y) with e|e <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (pivotal_square p hs x) with f|f <;>
    rw [e,f] at r <;> first | simpa only [neg_div,div_neg,neg_neg] using r |
      simpa only [neg_div,div_neg,neg_neg] using r.neg

theorem ratio_of_two (S : ClosedSimpleClasses ℂ C)
    (small : (univ.filter (· ∈ orbit (B) S.mem x)).card ≤ 2) (ha : S.mem a)
    (occ : (B).Occurs a x y) (one : x ≠ y → N a.rep x.rep y.rep ≤ 1) :
    IsIntegral ℤ (d y / d x) := by
  by_cases eq : x = y
  · rw [eq,div_self ((signed_weights C).nonzero y)]
    exact isIntegral_one
  apply ratio C x y
  intro V out hit
  apply crosses_of_one C (a := a) out hit
  · rw [coeff_eq]
    have nz := Nat.cast_ne_zero.mp ((Perron.occurs ..).mp occ)
    have h := one eq
    change (N a.rep x.rep y.rep : ℤ) = 1
    exact_mod_cast (by omega : N a.rep x.rep y.rep = 1)
  intro j hj oj
  by_contra ne
  have jx : j ≠ x := fun e => out (e ▸ hj)
  have sub : ({x,y,j} : Finset I) ⊆ univ.filter (· ∈ orbit (B) S.mem x) := by
    intro k hk
    simp only [mem_insert,mem_singleton] at hk
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases hk with rfl|rfl|rfl
    · exact self_mem (B) (fusionBasedRingData_isFusion ℂ).2 (closed_labels S) _
    · exact ⟨a,ha,occ⟩
    exact ⟨a,ha,oj⟩
  have card := (card_le_card sub).trans small
  simp [eq,jx.symm,Ne.symm ne] at card

theorem extend {G : Set I} (sub : G ⊆ T n)
    (base : ∀ a ∈ G, ∀ i ∈ piece C n x, ∀ j, (B).Occurs a i j →
      IsIntegral ℤ (d j / d i) ∧ IsIntegral ℤ (d i / d j))
    (ha : (B).Generated G a) :
    ∀ i ∈ piece C n x, ∀ j, (B).Occurs a i j →
      IsIntegral ℤ (d j / d i) ∧ IsIntegral ℤ (d i / d j) := by
  have incl := (B).generated_subset (closed_stage (B) n) sub
  induction ha with
  | of_mem h => exact base _ h
  | @unit a h =>
    have e : a = fusionUnitClass ℂ := by
      by_contra ne
      have u : (B).basis (fusionUnitClass ℂ) = 1 := fusionClassBasis_unit ℂ
      rw [← u,Module.Basis.repr_self,Finsupp.single_eq_of_ne ne] at h
      exact h rfl
    subst a
    intro i _ j ij
    obtain rfl := ((B).occurs_unit_left (fusionClassBasis_unit ℂ) _ _).mp ij
    rw [div_self ((signed_weights C).nonzero i)]
    exact ⟨isIntegral_one,isIntegral_one⟩
  | @dual b hb ih =>
    intro i hi j ij
    have hj := trans (B) (closed_stage (B) n) hi ⟨_,incl (.dual hb),ij⟩
    exact (ih j hj i (((B).occurs_left_dual b j i).mpr ij)).symm
  | @mul b c z hb hc bc h k =>
    intro i hi j ij
    obtain ⟨r,ir,rj⟩ := ((B).occurs_assoc b c i j).mp ⟨z,bc,ij⟩
    have hr := trans (B) (closed_stage (B) n) hi ⟨c,incl hc,ir⟩
    have v := k i hi r ir
    have w := h r hr j rj
    have nz := (signed_weights C).nonzero r
    exact ⟨by simpa only [div_mul_div_cancel₀ nz] using w.1.mul v.1,
      by simpa only [div_mul_div_cancel₀ nz] using v.2.mul w.2⟩

def Safe (U : Set I) (a : I) : Prop :=
  ∀ i ∈ U, ∀ j, (B).Occurs a i j → IsIntegral ℤ (d j / d i) ∧ IsIntegral ℤ (d i / d j)

theorem quotient {G : Set I} (s : ∀ i : I, i.rep ≅ (doubleDual C).obj i.rep)
    (sub : G ⊆ T n) (gen : T n ⊆ (B).Generated G)
    (base : ∀ a ∈ G, Safe (piece C n x) a) :
    IsIntegral ℤ (categoricalDimOfIso ℂ s / squaredNormOfIso ℂ (s x)) := by
  have all (y : I) (hy : y ∈ piece C n x) : IsIntegral ℤ (d y / d x) := by
    obtain ⟨a,ha,occ⟩ := hy
    exact (extend sub base (gen ha) x ((piece_eq_iff n x x).mp rfl) y occ).1
  obtain ⟨k,e⟩ := global_eq C s n x
  rw [e,norm_eq C s,mul_div_assoc]
  apply (isIntegral_natCast k).mul
  rw [weight,mass,sum_div]
  apply IsIntegral.sum
  intro i hi
  rw [← div_pow]
  exact (all _ (mem_filter.mp hi).2).pow 2

end OrbitDegree
end CatLib.Frobenius.Tower
