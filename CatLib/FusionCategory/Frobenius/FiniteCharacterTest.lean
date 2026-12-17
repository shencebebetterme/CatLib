/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 00:11:57 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.WordSpectrum
public import CatLib.FusionCategory.Frobenius.TraceDenominators
public import CatLib.FusionCategory.Frobenius.ConnectedCharacter

/-! # A finite test for a character with values in a number field -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open Module WordBound External
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace WordBound
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ G V)
local notation "tr" => LinearMap.trace ℂ V

omit [Group G] in
theorem bounded_words (s : Finset G) (n : ℕ) :
    {l : List G | letters s l ∧ l.length < n}.Finite := by
  choose T h using finite_words s
  apply Set.Finite.subset ((Finset.range n).biUnion T).finite_toSet
  exact fun l hl => Finset.mem_biUnion.mpr ⟨l.length,Finset.mem_range.mpr hl.2,
    (h _ _).mpr ⟨rfl,hl.1⟩⟩

omit [FiniteDimensional ℂ V] in
theorem multiple (F : TraceField ρ) (s : Finset G) (n : ℕ) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ x : List G, letters s x → x.length < n →
      IsIntegral ℤ (c * tr (ρ x.prod)) := by
  have := F.nf
  have : Algebra.IsAlgebraic ℤ F.K := ⟨fun z =>
    (IsFractionRing.isAlgebraic_iff ℤ ℚ F.K).mpr (Algebra.IsAlgebraic.isAlgebraic z)⟩
  let t := (bounded_words s n).image (fun x => F.value x.prod)
  obtain ⟨m,hm,int⟩ := Algebra.IsAlgebraic.exists_integral_multiples ℤ t.toFinset
  refine ⟨m,by exact_mod_cast hm,fun x hx len => ?_⟩
  have hi := (isIntegral_algebraMap_iff (B := ℂ)).mpr
    (int (F.value x.prod) (t.mem_toFinset.mpr ⟨x,⟨hx,len⟩,rfl⟩))
  rw [zsmul_eq_mul,map_mul,map_intCast] at hi
  exact hi

theorem repeat_word (l : List G) (m : ℕ) :
    ∃ w : List G, (∀ g ∈ w, g ∈ l) ∧ w.prod = l.prod ^ m := by
  induction m with
  | zero => exact ⟨[],by simp⟩
  | succ m ih =>
    obtain ⟨w,h,e⟩ := ih
    exact ⟨w ++ l,fun g hg => (List.mem_append.mp hg).elim (h g) id,
      by rw [List.prod_append,e,pow_succ]⟩

theorem trace_of_short (F : TraceField ρ) (s : Finset G)
    (short : ∀ x : List G, letters s x → x.length ≤ (finrank ℂ V)^2 →
      ∀ μ, End.HasEigenvalue (ρ x.prod) μ → IsIntegral ℤ μ)
    (l : List G) (hl : letters s l) : IsIntegral ℤ (tr (ρ l.prod)) := by
  let d := finrank ℂ V
  obtain ⟨c,hc,base⟩ := multiple ρ F s (d^2 + d^2*(d-1))
  apply trace_of_multiple (ρ l.prod) c hc
  intro m
  obtain ⟨w,hw,eq⟩ := repeat_word l m
  rw [← map_pow,← eq]
  by_contra bad
  obtain ⟨A,le,ne⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
    (show c * tr (ρ w.prod) ∉ (integralClosure ℤ ℂ).toSubring from bad)
  apply ne
  rw [← A.valuation_le_one_iff]
  exact uniform ρ A (c • tr) (s := s)
    (fun x hx len => (A.valuation_le_one_iff _).mpr (le (base x hx len)))
    (fun x hx len μ he => (A.valuation_le_one_iff _).mpr (le (short x hx len μ he)))
    w (fun g h => hl _ (hw g h))

open Constituent

theorem trace_of_short_connected (F : TraceField ρ) (s : Set G)
    (test : ∀ x : List G, (∀ g ∈ x, g ∈ s) → ConnectedSupport x → x.length ≤ (finrank ℂ V)^2 →
      ∀ μ, End.HasEigenvalue (ρ x.prod) μ → IsIntegral ℤ μ)
    (l : List G) (hl : ∀ g ∈ l, g ∈ s) : IsIntegral ℤ (tr (ρ l.prod)) := by
  revert l
  apply trace_of_connected
  intro w hw con
  induction hs : w.toFinset using Finset.strongInductionOn generalizing w with
  | _ S ih =>
    subst S
    apply trace_of_short ρ F w.toFinset _ w (fun _ => List.mem_toFinset.mpr)
    intro x hx len
    have sub : x.toFinset ⊆ w.toFinset := fun g h => hx g (List.mem_toFinset.mp h)
    rcases sub.eq_or_ssubset with eq|lt
    · have cx : ConnectedSupport x := by unfold ConnectedSupport; rw [eq]; exact con
      exact test x (fun g h => hw _ (List.mem_toFinset.mp (hx g h))) cx len
    intro μ hμ
    apply isIntegral_eigenvalue_of_integral_traces (ρ x.prod) _ hμ
    intro m _
    obtain ⟨u,hu,e⟩ := repeat_word x m
    rw [← map_pow,← e]
    refine trace_of_connected ρ (↑x.toFinset) ?_ u (fun g h => List.mem_toFinset.mpr (hu g h))
    intro z hz cz
    have le : z.toFinset ⊆ x.toFinset := fun g h => hz _ (List.mem_toFinset.mp h)
    exact ih _ (Finset.ssubset_of_subset_of_ssubset le lt) z
      (fun g h => hw _ (List.mem_toFinset.mp (sub (hz g h)))) cz rfl

end WordBound
end CatLib.Frobenius
