/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 11:23:51 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.WittArrangement

/-! # Differences and the translation coordinate -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Arrangement

namespace Diagonal

open MvPolynomial Submodule

variable {n : ℕ} {k K R S : Type} [Field k] [Field K] [Algebra k K]
    [CommRing R] [CommRing S] {x : Fin n → K}

abbrev Edge (n : ℕ) := {a : Fin n × Fin n // a.1 ≠ a.2}
abbrev Form (n : ℕ) := Option (Option (Edge n))

/-- The constant section, the sum of the coordinates, and directed differences. -/
def form (v : Fin n → R) : Form n → R
  | none => 1
  | some none => ∑ i, v i
  | some (some a) => v a.val.1 - v a.val.2

theorem form_map (φ : R →+* S) (v : Fin n → R) (b : Form n) :
    φ (form v b) = form (φ ∘ v) b := by
  rcases b with _|(_|e) <;> simp [form]

def longer (v : Fin n → R) : Option (Fin n) → R
  | none => 1
  | some i => v i

theorem tests (h : AlgebraicIndependent k x) (a : k) (b : Fin n → k) :
    ∃ l : K →ₗ[k] k, l 1 = a ∧ ∀ i, l (x i) = b i := by
  let f := (aeval (R := k) x).toLinearMap
  have inj : LinearMap.ker f = ⊥ :=
    LinearMap.ker_eq_bot.mpr (algebraicIndependent_iff_injective_aeval.mp h)
  let ev (y : Fin n → k) := (aeval y).toLinearMap.comp f.leftInverse
  have eq (y : Fin n → k) (p : MvPolynomial (Fin n) k) :
      ev y (aeval x p) = aeval y p := by
    change (aeval y).toLinearMap (f.leftInverse (f p)) = _
    rw [LinearMap.leftInverse_apply_of_inj inj]
    rfl
  have one (y) : ev y 1 = 1 := by simpa using eq y 1
  have var (y i) : ev y (x i) = y i := by simpa using eq y (X i)
  exact ⟨ev b + (a-1) • ev 0,by simp [one],fun i => by simp [var]⟩

theorem li (h : AlgebraicIndependent k x) : LinearIndependent k (longer x) := by
  rw [Fintype.linearIndependent_iff]
  intro g e i
  let v := fun j => if j = i then (1:k) else 0
  obtain ⟨l,o,w⟩ := tests h (v none) (fun j => v (some j))
  have eq (j) : l (longer x j) = v j := by cases j with
    | none => exact o
    | some j => exact w j
  have s := congrArg l e
  simpa only [map_sum,map_smul,eq,v,smul_eq_mul,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,map_zero] using s

theorem detect (h : AlgebraicIndependent k x) (hn : (n:k) ≠ 0) (b : Form n) :
    form x b ≠ 0 := by
  rcases b with _|(_|e)
  · exact one_ne_zero
  · obtain ⟨l,_,w⟩ := tests h 0 (fun _ => 1)
    intro h
    apply hn
    simpa [form,map_sum,w] using congrArg l h
  exact sub_ne_zero.mpr (h.injective.ne e.2)

def units (h : AlgebraicIndependent k x) (hn : (n:k) ≠ 0) (b : Form n) : Kˣ :=
  Units.mk0 _ (detect h hn b)

theorem recover (v : Fin n → R) (i : Fin n) :
    (n:R) * v i = (∑ j, v j) + ∑ j, (v i - v j) := by
  simp [Finset.sum_sub_distrib,nsmul_eq_mul]

theorem spans (x : Fin n → K) (hn : (n:k) ≠ 0) :
    span k (range (form x)) = span k (range (longer x)) := by
  let P := span k (range (form x))
  let Q := span k (range (longer x))
  have q (i) : x i ∈ Q := subset_span (mem_range_self (f := longer x) (some i))
  have d (i j) : x i - x j ∈ P := by
    by_cases h : i = j
    · rw [h,sub_self]; exact P.zero_mem
    exact subset_span (mem_range_self (f := form x) (some (some ⟨(i,j),h⟩)))
  apply le_antisymm <;> apply span_le.mpr <;> rintro _ ⟨b,rfl⟩
  · rcases b with _|(_|e)
    · exact subset_span (mem_range_self (f := longer x) none)
    · exact Q.sum_mem (fun i _ => q i)
    exact Q.sub_mem (q _) (q _)
  cases b with
  | none => exact subset_span (mem_range_self (f := form x) none)
  | some i =>
    have h : (n:k) • x i ∈ P := by
      rw [Algebra.smul_def,map_natCast,recover]
      exact P.add_mem (subset_span (mem_range_self (f := form x) (some none)))
        (P.sum_mem fun j _ => d i j)
    simpa [hn,longer] using P.smul_mem (n:k)⁻¹ h

theorem rank (h : AlgebraicIndependent k x) (hn : (n:k) ≠ 0) :
    Module.finrank k (span k (range (form x))) = n+1 := by
  rw [spans x hn,finrank_span_eq_card (li h),Fintype.card_option,Fintype.card_fin]

def flags (h : AlgebraicIndependent k x) (hn : (n:k) ≠ 0) (i) :
    Flag k (values (units h hn)) i n :=
  (Greedy.exists_flag k (form x) i (rank h hn) (detect h hn)).some

theorem field_eq (h : AlgebraicIndependent k x) (hn : (n:k) ≠ 0) :
    fieldOf k (units h hn) = IntermediateField.adjoin k (range x) := by
  let F := IntermediateField.adjoin k (range x)
  let G := fieldOf k (units h hn)
  apply le_antisymm <;> apply IntermediateField.adjoin_le_iff.mpr
  · rintro _ ⟨b,rfl⟩
    have v (i) : x i ∈ F := IntermediateField.subset_adjoin _ _ (mem_range_self _)
    change form x b ∈ F
    rcases b with _|(_|e)
    · exact F.one_mem
    · exact F.sum_mem (fun i _ => v i)
    exact F.sub_mem (v _) (v _)
  rintro _ ⟨i,rfl⟩
  have z : span k (range (form x)) ≤ G.toSubalgebra.toSubmodule :=
    span_le.mpr (IntermediateField.subset_adjoin _ _)
  rw [spans x hn] at z
  exact z (subset_span (mem_range_self (f := longer x) (some i)))

end Diagonal

end Arrangement

end CatLib.Frobenius.External.Companion.Specialization
