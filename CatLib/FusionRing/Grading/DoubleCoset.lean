/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 22:30:06 +08:00
-/
module

public import CatLib.GroupTheory.DoubleCosetSeries
public import CatLib.FusionRing.Grading.Subgroups

/-! # Double-coset gradings of based rings

A compatible grading gives the upper bound on the central series.
For the reverse inclusion we require that each pair of simple labels
realize the full product support of its degrees. Realizing those degrees
only after taking a union over the two homogeneous components is weaker.
-/

@[expose] public section
noncomputable section
namespace CatLib
open DoubleCosetSupport
variable {G ι A : Type*} [Group G] [Ring A]

structure DoubleCosetGrading (B : BasedRingData ι A) (H : Subgroup G) where
  degree : ι → Label H
  unit : ∀ {i}, B.basis.repr 1 i ≠ 0 → degree i = DoubleCoset.mk H H 1
  dual : ∀ {i} {g : G}, degree i = DoubleCoset.mk H H g →
    degree (B.dual i) = DoubleCoset.mk H H g⁻¹
  mul : ∀ {i j l}, B.coeff i j l ≠ 0 → Occurs H (degree i) (degree j) (degree l)

namespace DoubleCosetGrading
variable {B : BasedRingData ι A} {H : Subgroup G} (γ : DoubleCosetGrading B H)
local notation "q" => DoubleCoset.mk H H

/-- Definition 3.3 expressed using the support of the product of two entire components. -/
def Faithful : Prop := Function.Surjective γ.degree ∧
  ∀ a b c, Occurs H a b c → ∃ i j l, γ.degree i = a ∧ γ.degree j = b ∧
    γ.degree l = c ∧ B.coeff i j l ≠ 0

/-- Every individual pair realizes every allowed output degree. -/
structure FullProducts : Prop where
  surj : Function.Surjective γ.degree
  lift : ∀ {i j : ι} {x y : G}, γ.degree i = q x → γ.degree j = q y →
    ∃ l, γ.degree l = q (x*y) ∧ B.coeff i j l ≠ 0

variable {γ}

theorem FullProducts.faithful (full : γ.FullProducts) : γ.Faithful := by
  refine ⟨full.surj, ?_⟩
  rintro a b c ⟨x,y,rfl,rfl,rfl⟩
  obtain ⟨i,hi⟩ := full.surj (q x)
  obtain ⟨j,hj⟩ := full.surj (q y)
  obtain ⟨l,hl,nz⟩ := full.lift hi hj
  exact ⟨i,j,l,hi,hj,hl,nz⟩

variable (γ)
theorem preimage_closed (T : Closed H) :
    B.IsClosedSupport {i | γ.degree i ∈ T} where
  unit {i} h := by
    change γ.degree i ∈ T
    rw [γ.unit h]
    exact T.unit
  dual {i} h := by
    have e := (DoubleCoset.out_eq' (γ.degree i)).symm
    change γ.degree (B.dual i) ∈ T
    rw [γ.dual e]
    apply T.inv
    rw [← e]
    exact h
  mul a b m := Closed.product a b (γ.mul m)

theorem adjoint_le {s : Set ι} {T : Closed H} (le : ∀ i ∈ s, γ.degree i ∈ T) :
    ∀ i ∈ B.adjointSupport s, γ.degree i ∈ T.adjoint := by
  apply B.generated_subset (γ.preimage_closed T.adjoint)
  rintro l ⟨i,hi,coeff⟩
  obtain ⟨x,y,hx,hy,eq⟩ := γ.mul coeff
  have e : q x = q y⁻¹ := by
    rw [← γ.dual (i := B.dual i) hy.symm, B.dual_involutive, hx]
  have step := (T.adjoint_le_iff T.adjoint).mp le_rfl x y⁻¹
    (hx.symm ▸ le i hi) e
  change γ.degree l ∈ T.adjoint
  rwa [inv_inv, eq] at step

theorem series_le (n : ℕ) :
    ∀ i ∈ B.upperCentralSeries n, γ.degree i ∈ series H n := by
  induction n with
  | zero =>
    intro i _
    exact ⟨(γ.degree i).out, trivial, DoubleCoset.out_eq' _⟩
  | succ n ih => exact γ.adjoint_le ih

/-- The upper bound only needs compatibility. -/
theorem neutral_after {n : ℕ} (term : normalSeries H n = H) :
    B.upperCentralSeries n ⊆ {i | γ.degree i = q 1} :=
  fun i hi => (trivial_iff H n).mpr term _ (γ.series_le n i hi)

variable {γ} (full : γ.FullProducts)

/-- A closed set of simple labels has closed image under a grading with full products. -/
def FullProducts.image (full : γ.FullProducts) {s : Set ι} (hs : B.IsClosedSupport s)
    (hu : B.IsUnital) : Closed H where
  carrier := γ.degree '' s
  unit := by
    obtain ⟨i,e⟩ := hu
    have nz : B.basis.repr 1 i ≠ 0 := by rw [← e]; simp
    exact ⟨i,hs.unit nz,γ.unit nz⟩
  inv := by
    rintro x ⟨i,hi,e⟩
    exact ⟨_,hs.dual hi,γ.dual e⟩
  mul := by
    rintro x y ⟨i,hi,a⟩ ⟨j,hj,b⟩
    obtain ⟨l,e,c⟩ := full.lift a b
    exact ⟨l,hs.mul hi hj c,e⟩

include full in
/-- Exact agreement of the supports at every stage gives the lower class bound. -/
theorem FullProducts.series_eq (hu : B.IsUnital) (n : ℕ) :
    γ.degree '' B.upperCentralSeries n = (series H n : Set (Label H)) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨i,hi,rfl⟩
    exact γ.series_le n i hi
  induction n with
  | zero =>
    intro a _
    obtain ⟨i,hi⟩ := full.surj a
    exact ⟨i, Set.mem_univ _,hi⟩
  | succ n ih =>
    have cl : B.IsClosedSupport (B.upperCentralSeries (n+1)) :=
      ⟨fun h => .unit h,fun h => .dual h,fun i j c => .mul i j c⟩
    change (series H n).adjoint ≤ full.image cl hu
    apply ((series H n).adjoint_le_iff _).mpr
    intro x y hx eq
    obtain ⟨i,hi,e⟩ := ih hx
    obtain ⟨l,hl,c⟩ := full.lift e (γ.dual (e.trans eq))
    exact ⟨l,BasedRingData.Generated.of_mem ⟨i,hi,c⟩,hl⟩

include full in
theorem FullProducts.subnormal_of_nilpotent (nil : B.IsNilpotent) : H.IsSubnormal := by
  obtain ⟨hu,n,e⟩ := nil
  apply (nilpotent_iff_subnormal H).mp
  refine ⟨n,fun a ha => ?_⟩
  rw [← show a ∈ (series H n : Set (Label H)) ↔ a ∈ series H n from Iff.rfl,
    ← full.series_eq hu, e] at ha
  obtain ⟨i,hi,rfl⟩ := ha
  change B.basis i = 1 at hi
  exact γ.unit (by rw [← hi]; simp)

private theorem monotone_adjoint (B : BasedRingData ι A) : Monotone B.adjointSupport := by
  intro s t le
  apply B.generated_subset (T := B.adjointSupport t)
    ⟨fun h => .unit h,fun h => .dual h,fun i j c => .mul i j c⟩
  rintro l ⟨i,hi,c⟩
  exact .of_mem ⟨i,le hi,c⟩

private theorem iterate_adjoint (B : BasedRingData ι A) (m n : ℕ) :
    B.adjointSupport^[m] (B.upperCentralSeries n) = B.upperCentralSeries (n+m) := by
  induction m with
  | zero => rfl
  | succ m prev => rw [Function.iterate_succ_apply', prev, ← Nat.add_assoc]; rfl

/-- Nilpotence of the neutral support, measured in the ambient fusion rules. -/
def NeutralTerminates (γ : DoubleCosetGrading B H) (m : ℕ) : Prop :=
  B.adjointSupport^[m] {i | γ.degree i = q 1} ⊆ {i | B.basis i = 1}

/-- If H has defect at most n and the neutral part has class at most m,
the whole ring has class at most n + m. -/
theorem upper_bound {n m : ℕ} (term : normalSeries H n = H)
    (neutral : γ.NeutralTerminates m) :
    B.upperCentralSeries (n+m) = {i | B.basis i = 1} := by
  apply Set.Subset.antisymm
  · rw [← iterate_adjoint]
    exact Set.Subset.trans ((Monotone.iterate (monotone_adjoint B) m) (γ.neutral_after term)) neutral
  · intro i hi
    have unit : B.basis.repr 1 i ≠ 0 := by rw [← show B.basis i = 1 from hi]; simp
    generalize n + m = j
    cases j with
    | zero => trivial
    | succ j => exact .unit unit

include full in
theorem FullProducts.nilpotent_iff (hu : B.IsUnital) :
    B.IsNilpotent ↔ H.IsSubnormal ∧ ∃ m, γ.NeutralTerminates m := by
  constructor
  · intro nil
    obtain ⟨m,term⟩ := nil.2
    refine ⟨full.subnormal_of_nilpotent nil,m,?_⟩
    have e := iterate_adjoint B m 0
    rw [Nat.zero_add, term] at e
    exact Set.Subset.trans ((Monotone.iterate (monotone_adjoint B) m) (Set.subset_univ _)) e.le
  · rintro ⟨sub,m,neutral⟩
    obtain ⟨n,term⟩ := (nilpotent_iff_subnormal H).mpr sub
    exact ⟨hu,n+m,upper_bound ((trivial_iff H n).mp term) neutral⟩

end DoubleCosetGrading
end CatLib
