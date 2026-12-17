/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 15:54:03 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.PointSections
public import CatLib.Models.GradedVec.Twist.EtaleDimension

/-! # Interpolation on the orbit of a graded point

Degree-one elements separate distinct cosets in G/H. On each homogeneous
component the image of the orbit map is stable under the associated
diagonal operators. Finite interpolation isolates any one active coset.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory GradedVec
open scoped Classical

/-- A linear space of functions on a finite set is the whole function space
if it has full support and is stable under pointwise multiplication by
a family of functions separating points. -/
theorem surjective_of_separating_multipliers {k V ι : Type*} [Field k]
    [AddCommGroup V] [Module k V] [Fintype ι] (T : V →ₗ[k] (ι → k))
    (support : ∀ i, ∃ v, T v i ≠ 0)
    (separates : ∀ i j, i ≠ j → ∃ d : ι → k, d i ≠ d j ∧ ∀ v, ∃ w, T w = d * T v) :
    Function.Surjective T := by
  have isolate (i : ι) (s : Finset ι) (hi : i ∉ s) :
      ∃ v, T v i ≠ 0 ∧ ∀ j ∈ s, T v j = 0 := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨v,hv⟩ := support i
      exact ⟨v,hv,by simp⟩
    | @insert j s _ ih =>
      rw [Finset.mem_insert,not_or] at hi
      obtain ⟨v,hv,zero⟩ := ih hi.2
      obtain ⟨d,hd,mul⟩ := separates i j hi.1
      obtain ⟨w,hw⟩ := mul v
      refine ⟨w - d j • v,?_,?_⟩
      · rw [map_sub,map_smul,hw,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,← sub_mul]
        exact mul_ne_zero (sub_ne_zero.mpr hd) hv
      · intro t ht
        rw [map_sub,map_smul,hw,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply]
        rcases Finset.mem_insert.mp ht with rfl | ht
        · exact sub_self _
        · rw [zero t ht,mul_zero,mul_zero,sub_zero]
  intro f
  change f ∈ LinearMap.range T
  rw [← Finset.univ_sum_single f]
  apply Submodule.sum_mem
  intro i _
  obtain ⟨v,hv,zero⟩ := isolate i (Finset.univ.erase i) (Finset.notMem_erase _ _)
  refine ⟨(f i / T v i) • v,?_⟩
  funext j
  rw [map_smul,Pi.smul_apply,smul_eq_mul]
  by_cases e : j = i
  · subst j
    rw [Pi.single_eq_same,div_mul_cancel₀ _ hv]
  · rw [Pi.single_eq_of_ne e,zero j (by simp [e]),mul_zero]

namespace TwistedGradedVec.GradedPoint
universe u
variable {G k : Type u} [Group G] [Field k] {ω : G → G → G → kˣ}
  {h : IsAssociatorCocycle ω} {L : Center (TwistedGradedVec ω h)} [MonObj L]
  (B : GradedPoint L) (n : IsNormalizedAssociator ω)
local notation "r" => centralTransport L

/-- Evaluations on L₁ distinguish the cosets of the stabilizer. -/
theorem separate_frames (x y : G) (ne : x⁻¹*y ∉ B.stabilizer n) :
    ∃ v, B.atFrame 1 x v ≠ B.atFrame 1 y v := by
  by_contra! eq
  apply ne
  intro u
  have px : 1*x=x*1 := by simp
  obtain ⟨v,rfl⟩ := (r x px).surjective u
  have e := eq v
  rw [B.atFrame_eq px,B.atFrame_eq (show 1*y=y*1 by simp)] at e
  rw [neutral_comp n]
  simpa only [mul_inv_cancel_left] using e.symm

variable [Fintype G] [IsCommMonObj L]
local notation "P" => B.datum n

/-- The orbit of the graded point spans every homogeneous line in A. -/
theorem sectionMap_surjective (a : G) : Function.Surjective (B.sectionMap n a) := by
  let T := ((P).coordinates h n a).toLinearMap.comp (B.sectionMap n a)
  have surj : Function.Surjective T := by
    apply surjective_of_separating_multipliers
    · intro i
      obtain ⟨v,hv⟩ := B.mem_support.mp i.property
      have p := ConjugationAction.target_eq a i.val.out
      obtain ⟨w,hw⟩ := (r i.val.out p).surjective v
      exact ⟨w,show B.eval _ (r i.val.out p w) ≠ 0 by rw [hw]; exact hv⟩
    · intro i j ne
      have diff : i.val.out⁻¹*j.val.out ∉ B.stabilizer n := by
        intro mem
        have eq : (QuotientGroup.mk i.val.out : G ⧸ (P).H) = QuotientGroup.mk j.val.out :=
          QuotientGroup.eq.mpr mem
        rw [QuotientGroup.out_eq',QuotientGroup.out_eq'] at eq
        exact ne (Subtype.ext eq)
      obtain ⟨v,hv⟩ := B.separate_frames n _ _ diff
      let d : (P).activeCosets a → k := fun q => ((P).γ 1 1 : k) * B.atFrame 1 q.val.out v
      refine ⟨d,fun e => hv (mul_left_cancel₀ ((P).γ 1 1).ne_zero e),fun w =>
        ⟨gradedMul L (one_mul a) v w,?_⟩⟩
      funext q
      have eq := congrArg (fun f : (P).transferFiber a => f.val q.val.out)
        (B.sectionMap_mul n (one_mul a) v w)
      refine eq.trans ?_
      change ((P).blockProduct 1 a q.val.out : k) * B.atFrame 1 q.val.out v *
        B.atFrame a q.val.out w = d q * B.atFrame a q.val.out w
      rw [(P).blockProduct_one_left n q.property]
  intro f
  obtain ⟨v,hv⟩ := surj ((P).coordinates h n a f)
  exact ⟨v,((P).coordinates h n a).injective hv⟩

/-- The central algebra morphism L → A(H,F,γ,ε) is an epimorphism. -/
theorem orbitMap_epi : Epi (B.orbitMap n) := by
  have (g : Discrete G) : Epi ((B.orbitMap n).f.hom.app g) :=
    (ModuleCat.epi_iff_surjective _).mpr (B.sectionMap_surjective n g.as)
  have ep : Epi (B.orbitMap n).f :=
    (IsFinite k G).ι.epi_of_epi_map (NatTrans.epi_of_epi_app (B.orbitMap n).f.hom)
  exact (Center.forget _).epi_of_epi_map ep

end TwistedGradedVec.GradedPoint
end CatLib
