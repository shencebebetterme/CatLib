/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 06:29:24 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.JointCharacters
public import CatLib.FusionCategory.Frobenius.DimensionField

/-! # A field-degree obstruction on arbitrary adjoint orbits -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower
open CategoryTheory MonoidalCategory FusionCenter Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
variable {C : Type 1} [Category.{0} C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "I" => SimpleClass C
local notation "B" => fusionBasedRingData (C := C) ℂ
attribute [local instance] centerRigid Abelian.hasFiniteBiproducts ClosedSimpleClasses.fusionCategory
open Module
namespace OrbitDegree
local notation "d" => IntrinsicSphericalization.simpleDimension C
local notation "T" => BasedRingData.upperCentralSeries (fusionBasedRingData (C := C) ℂ)
variable {n : ℕ} {x b : SimpleClass C}
open IntrinsicSphericalization
variable (p : PivotalStructure C) (hs : p.IsSpherical)
local notation "δ" => fun i : SimpleClass C => pivotalDimension ℂ p (SimpleClass.rep i)
open PrimeOrbit
local notation "P" => product

local notation "f" => Perron.f
open IntermediateField

variable (C) in
def fpField (n : ℕ) : IntermediateField ℚ ℂ :=
  adjoin ℚ (Set.range (fun i : ↥(univ.filter (· ∈ T n)) => (f i.val : ℂ)))

theorem fp_finite (n : ℕ) : FiniteDimensional ℚ (fpField C n) := by
  unfold fpField
  apply IntermediateField.finiteDimensional_adjoin
  rintro _ ⟨i,rfl⟩
  exact ((isIntegral_algebraMap_iff (R := ℤ) (A := ℝ) («B» := ℂ)).mpr
    (fusionFPDim_isIntegral ℂ i.val.rep)).tower_top

def PositiveStage (n : ℕ) : Prop :=
  ∃ σ : ℂ ≃ₐ[ℚ] ℂ, ∀ a ∈ T n, σ (δ a) = (f a : ℂ)

def act (n : ℕ) (x a : I) : Module.End ℂ
    (↥(univ.filter (· ∈ piece C n x)) → ℂ) :=
  Matrix.mulVecLin (fun i j => (P a i.val j.val : ℂ))

theorem eigen (w : I → ℂ) (hw : Multiplicative w)
    (σ : ℂ ≃ₐ[ℚ] ℂ) (hb : b ∈ T n) (x : I) :
    act n x b (fun i => σ (w i.val)) = σ (w b) • (fun i => σ (w i.val)) := by
  funext i
  let S := univ.filter (· ∈ piece C n x)
  change ∑ j : S, (P b i.val j.val : ℂ) * σ (w j.val) = σ (w b) * σ (w i.val)
  have eq := hw b i.val
  change ∑ j, (P b i.val j : ℂ)*w j = _ at eq
  rw [← map_mul,← eq,map_sum]
  simp only [map_mul,map_intCast]
  refine (sum_subtype S (by simp : ∀ j, j ∈ S ↔ j ∈ S)
    (fun j => (P b i.val j : ℂ) * σ (w j))).symm.trans (sum_subset (subset_univ S) ?_)
  intro j _ miss
  have zero : P b i.val j = 0 := by
    by_contra nz
    exact miss (mem_filter.mpr ⟨mem_univ _,product_inside hb (mem_filter.mp i.property).2 nz⟩)
  rw [zero,Int.cast_zero,zero_mul]

theorem fp_character : Multiplicative (fun i : I => (f i : ℂ)) := by
  intro c y
  simpa only [value,LinearMap.coe_mk,AddHom.coe_mk,product,Int.cast_natCast,Perron.N,
    Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast]
    using congrArg Complex.ofReal (Perron.row c y)

include hs in
theorem character_bound (n : ℕ) (x : I) (apart : ¬ PositiveStage p n) :
    finrank ℚ (orbitSpan n x) + finrank ℚ (fpField C n) ≤
      (univ.filter (· ∈ piece C n x)).card := by
  let S := univ.filter (· ∈ T n)
  let O := univ.filter (· ∈ piece C n x)
  let u (i : S) := δ i.val
  let v (i : S) := (f i.val : ℂ)
  let D := dimField (T n)
  let E := fpField C n
  have deg : finrank ℚ D = finrank ℚ (orbitSpan n x) :=
    (field_degree (closed_stage (B) n)).trans (stage_eq p hs n x).symm
  have inO : x ∈ O := mem_filter.mpr ⟨mem_univ _,
    self_mem (B) (fusionBasedRingData_isFusion ℂ).2 (closed_stage (B) n) x⟩
  let fp : FiniteDimensional ℚ (adjoin ℚ (Set.range v)) := fp_finite (C := C) n
  let fd : FiniteDimensional ℚ (adjoin ℚ (Set.range (fun i : S => d i.val))) := by
    change FiniteDimensional ℚ (dimField (T n)).toSubalgebra.toSubmodule
    rw [field_space (closed_stage (B) n)]
    exact FiniteDimensional.span_of_finite ℚ (Set.finite_range _)
  obtain ⟨τ,sep⟩ := conjugate_rows (fun i : S => d i.val)
  obtain ⟨ρ,inj⟩ := conjugate_rows v
  have piv : Function.Injective (fun i => τ i ∘ u) := by
    intro i j eq
    apply sep
    funext k
    have e : τ i (pivotalDimension ℂ p k.val.rep) = τ j (pivotalDimension ℂ p k.val.rep) := congrFun eq k
    change τ i (d k.val) = τ j (d k.val)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (pivotal_square p hs k.val) with r|r
    · rwa [← r]
    rwa [r,map_neg,map_neg,neg_inj] at e
  have no : ¬ ∃ σ : ℂ ≃ₐ[ℚ] ℂ, ∀ a, σ (u a) = v a := by
    rintro ⟨σ,eq⟩
    exact apart ⟨σ,fun a ha => eq ⟨a,mem_filter.mpr ⟨mem_univ _,ha⟩⟩⟩
  let W : Fin (finrank ℚ D) ⊕ Fin (finrank ℚ E) → ↥O → ℂ :=
    Sum.elim (fun i j => τ i (δ j.val)) (fun i j => ρ i (f j.val : ℂ))
  have bound := joint_bound (fun a : S => act n x a.val) W _ (by
    rintro (i|i) eq
    · exact ((map_ne_zero (τ i)).mpr (simple_quantumDimension_ne_zero ℂ (X := x.rep)
        (p.iso.app _))) (congrFun eq ⟨x,inO⟩)
    exact ((map_ne_zero (ρ i)).mpr (Complex.ofReal_ne_zero.mpr (Perron.pos x).ne'))
      (congrFun eq ⟨x,inO⟩)) (disjoint_rows piv inj no) (by
        rintro (i|i) a
        · exact eigen (δ) (pivot_product p) (τ i) (mem_filter.mp a.property).2 x
        exact eigen _ fp_character (ρ i) (mem_filter.mp a.property).2 x)
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_coe,deg] at bound
  exact bound

include hs in
theorem positive_of_short
    (short : (univ.filter (· ∈ piece C n x)).card <
      finrank ℚ (orbitSpan n x) + finrank ℚ (fpField C n)) : PositiveStage p n :=
  by_contra fun apart => short.not_ge (character_bound p hs n x apart)

include hs in
theorem positive_of_full
    (full : (univ.filter (· ∈ piece C n x)).card ≤ finrank ℚ (orbitSpan n x)) :
    PositiveStage p n := by
  let := fp_finite (C := C) n
  exact positive_of_short p hs (full.trans_lt (Nat.lt_add_of_pos_right (finrank_pos (R := ℚ))))

end OrbitDegree
end CatLib.Frobenius.Tower
