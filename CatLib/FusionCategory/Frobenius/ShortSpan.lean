/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 05:13:38 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TraceSplitting
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # A finite trace test for complete reducibility

If the generators act projectively, extra scalar generators cost
nothing. In dimension d the words of length strictly less than d²
already span the entire image algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.ShortSpan
open Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
    (ρ : Representation K G V) (s : Set G)

def words (k : ℕ) : Set (End K V) :=
  {T | ∃ l : List G, l.length < k ∧ (∀ a ∈ l, a ∈ s) ∧ ρ l.prod = T}

def stage (k : ℕ) : Submodule K (End K V) := Submodule.span K (words ρ s k)

theorem mono : Monotone (stage ρ s) := by
  intro i j h
  apply Submodule.span_mono
  rintro _ ⟨l,hl,t,rfl⟩
  exact ⟨l,hl.trans_le h,t,rfl⟩

theorem next {k : ℕ} {g : G} (hg : g ∈ s) {Y : End K V} (h : Y ∈ stage ρ s k) :
    ρ g * Y ∈ stage ρ s (k+1) := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨l,hl,t,rfl⟩ := h
    refine Submodule.subset_span ⟨g :: l,by simpa using hl,?_,by rw [List.prod_cons,map_mul]⟩
    simpa using And.intro hg t
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ x y => rw [mul_add]; exact Submodule.add_mem _ x y
  | smul _ _ _ h => rw [Algebra.mul_smul_comm]; exact Submodule.smul_mem _ _ h

variable [FiniteDimensional K V]

private def stabilizer (W : Submodule K (End K V)) : Subgroup G where
  carrier := {g | ∀ Y ∈ W, ρ g * Y ∈ W}
  one_mem' := by intro Y h; rwa [map_one,one_mul]
  mul_mem' := by
    intro g h a b Y hy
    rw [map_mul,mul_assoc]
    exact a _ (b _ hy)
  inv_mem' := by
    intro g a Y hy
    let f : W →ₗ[K] W := (LinearMap.mulLeft K (ρ g)).restrict (fun x hx => a x hx)
    have inj : Function.Injective f := by
      intro u v e
      have he : ρ g * u.val = ρ g * v.val := congrArg Subtype.val e
      have t := congrArg (ρ g⁻¹ * ·) he
      rw [← mul_assoc,← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul,one_mul] at t
      exact Subtype.ext t
    obtain ⟨u,hu⟩ := LinearMap.surjective_of_injective inj ⟨Y,hy⟩
    have eq : ρ g * u.val = Y := congrArg Subtype.val hu
    rw [← eq,← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]
    exact u.property

/-- Extra generators acting by scalars need not be counted in the words. -/
def Generates : Prop :=
  ∀ H : Subgroup G, s ⊆ H → (∀ g : G, (∃ a : K, ρ g = a • 1) → g ∈ H) → ⊤ ≤ H

theorem full (gen : Generates ρ s) :
    stage ρ s (finrank K V ^ 2) = Submodule.span K (Set.range ρ) := by
  have plateau : ∃ k ≤ finrank K V ^ 2, stage ρ s k = stage ρ s (k+1) := by
    by_contra! bad
    have grow (i) (hi : i ≤ finrank K V ^ 2 + 1) : i ≤ finrank K (stage ρ s i) := by
      induction i with
      | zero => exact Nat.zero_le _
      | succ i ih =>
        have lt := Submodule.finrank_lt_finrank_of_lt
          (lt_of_le_of_ne (mono ρ s (Nat.le_succ i)) (bad i (by omega)))
        exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt lt)
    have dim := (stage ρ s (finrank K V ^ 2 + 1)).finrank_le
    rw [finrank_linearMap,← pow_two] at dim
    exact (Nat.not_succ_le_self _) ((grow _ le_rfl).trans dim)
  obtain ⟨k,hk,eq⟩ := plateau
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨l,_,_,rfl⟩
    exact Submodule.subset_span (Set.mem_range_self _)
  have one : (1 : End K V) ∈ stage ρ s k := by
    rw [eq]
    exact Submodule.subset_span ⟨[],by simp,by simp,by simp⟩
  have h : ⊤ ≤ stabilizer ρ (stage ρ s k) := by
    apply gen
    · intro g hg Y hy
      rw [eq]
      exact next ρ s hg hy
    rintro g ⟨a,e⟩ Y hy
    rw [e,Algebra.smul_mul_assoc,one_mul]
    exact Submodule.smul_mem _ _ hy
  apply Submodule.span_le.mpr
  rintro _ ⟨g,rfl⟩
  apply mono ρ s hk
  have m : ρ g * 1 ∈ stage ρ s k := h (Subgroup.mem_top g) _ one
  rwa [mul_one] at m

def Separates : Prop :=
  ∀ X ∈ stage ρ s (finrank K V ^ 2),
    (∀ Y ∈ words ρ s (finrank K V ^ 2), LinearMap.trace K V (Y * X) = 0) → X = 0

theorem semisimple_iff [CharZero K] (gen : Generates ρ s) :
    ρ.IsSemisimpleRepresentation ↔ Separates ρ s := by
  rw [semisimple_iff_trace_separates,← full ρ s gen]
  constructor
  · intro h X hx test
    apply h X hx
    intro Y hy
    induction hy using Submodule.span_induction with
    | mem _ hm => exact test _ hm
    | zero => rw [zero_mul,map_zero]
    | add _ _ _ _ a b => rw [add_mul,map_add,a,b,zero_add]
    | smul a _ _ h => rw [Algebra.smul_mul_assoc,map_smul,h,smul_zero]
  exact fun h X hx t => h X hx (fun _ hy => t _ (Submodule.subset_span hy))

end CatLib.Frobenius.ShortSpan
