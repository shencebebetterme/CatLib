/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:35:15 +08:00
-/
module

public import CatLib.Modular.WZW.AdjointLabel
public import CatLib.Modular.WZW.BoundedAbove
public import CatLib.Modular.WZW.ClosedSummand

/-! # Highest vectors at maximal signed level

Raising powers never lower signed level. Maximizing the ordinary height
within a top level therefore gives a highest vector. In the adjoint
simple the highest line is the entire signed-level-two space.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW
open CategoryTheory QuantumGroup QuantumGroup.Lusztig DynkinType
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {t : DynkinType} {k : ℕ}
local notation "I" => Fin t.rank
local notation "D" => t.quantumDatum k

/-- Any module with a nonempty top level has a highest vector at that level. -/
theorem DynkinType.BoundedAbove.highest_level {X : t.TypeOneModules k} {m : ℕ}
    (h : BoundedAbove X (m+1)) (hn : ¬ BoundedAbove X m) :
    ∃ (a : Weight t (m+1)) (v : X.obj.obj.V), t.level a.val = m+1 ∧
      GradedHighest a.val X.obj v := by
  let := X.obj.p.basis.fintypeIndexOfRankLtAleph0 (Module.rank_lt_aleph0 ℂ X.obj.obj.V)
  let s := Finset.univ.filter (fun j => (m : ℤ) < t.signedLevel (X.obj.p.degree j))
  have hs : s.Nonempty := by
    unfold BoundedAbove at hn
    obtain ⟨j,hj⟩ := not_forall.mp hn
    exact ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_not_ge hj⟩⟩
  obtain ⟨j,hj,hm⟩ := s.exists_max_image (fun i => t.height (X.obj.p.degree i)) hs
  let d := X.obj.p.degree j
  let x := X.obj.p.basis j
  have hd : (m : ℤ) < t.signedLevel d := (Finset.mem_filter.mp hj).2
  have he : X.obj.p.proj d x = x := by simp [d,x]
  have hx : x ≠ 0 := X.obj.p.basis.ne_zero j
  have kill (i : I) (n : ℕ) (hp : 0 < n) : X.obj.obj.ρ (dp (D) .pos i n) x = 0 := by
    by_contra ne
    obtain ⟨l,hl⟩ := degree_of_proj X ((X.property _ _ he).shift .pos i n).proj ne
    have g : displacement (D) .pos i n = n • t.cartan i := by
      ext u
      simp [displacement_pos]
    rw [g] at hl
    have mem : l ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
      rw [hl,map_add,map_nsmul]
      exact hd.trans_le (le_add_of_nonneg_right (nsmul_nonneg (t.signedLevel_simple i) n))⟩
    have le : t.height (X.obj.p.degree l) ≤ t.height d := hm l mem
    rw [hl,map_add,map_nsmul,t.height_simple,nsmul_eq_mul] at le
    have := t.d_pos i
    exact not_lt_of_ge le (lt_add_of_pos_right _ (by positivity))
  let b := fun i => (d i).toNat
  have hb : (fun i => (b i : ℤ)) = d := by
    ext i
    have hi : X.obj.HighestAt i d x := ⟨X.property d x he,kill i⟩
    exact Int.toNat_of_nonneg (hi.nonneg hx)
  have eq : t.level b = m+1 := by
    have e : t.signedLevel d ≤ ((m+1 : ℕ) : ℤ) := h j
    rw [← hb,t.signedLevel_cast] at e hd
    omega
  refine ⟨⟨b,eq.le⟩,x,eq,Weight.gradedHighest_of_killed _ ?_ hx kill⟩
  change X.obj.p.proj (fun i => (b i : ℤ)) x = x
  rw [hb,he]

namespace Weight
variable (a : Weight t k) (ha : a.val = t.adjointLabel)
local notation "X" => a.alcoveModule
include ha

private theorem proj_beside_adjoint {f : t.restricted k} (hf : f ∈ rootPart (D) .neg)
    (b : I → ℤ) (hb : t.signedLevel a.degree ≤ t.signedLevel b) (ne : a.degree ≠ b) :
    (X).p.proj b ((X).obj.ρ f a.alcoveVector) = 0 := by
  revert b
  refine rootPart_induction (D) .neg (P := fun g => ∀ b,
    t.signedLevel a.degree ≤ t.signedLevel b → a.degree ≠ b →
      (X).p.proj b ((X).obj.ρ g a.alcoveVector) = 0) hf ?_ ?_ ?_ ?_
  · intro b _ ne
    rw [map_one, Module.End.one_apply]
    have e := (X).p.projectors.apply_of_mem (b := a.degree)
      ⟨a.alcoveVector,a.alcoveVector_highest.proj⟩ b
    rw [ite_eq_right ne] at e
    exact e
  · intro r g ih b hb ne
    rw [map_smul, LinearMap.smul_apply, map_smul, ih b hb ne, smul_zero]
  · intro f g ih ig b hb ne
    rw [map_add, LinearMap.add_apply, map_add, ih b hb ne, ig b hb ne, add_zero]
  · intro i n f ih b hb ne
    by_cases hn : n = 0
    · rw [hn,dp_zero,one_mul]
      exact ih b hb ne
    have e : displacement (D) .neg i n = -(n • t.cartan i) := by
      ext j
      simp [displacement_neg]
    rw [map_mul, Module.End.mul_apply, WeightModule.proj_dp,e,sub_neg_eq_add]
    have hs := t.signedLevel_simple i
    by_cases he : a.degree = b + n • t.cartan i
    · have z : t.signedLevel (t.cartan i) = 0 := by
        by_contra h
        rw [he,map_add,map_nsmul,nsmul_eq_mul] at hb
        exact not_lt_of_ge hb (lt_add_of_pos_right _
          (mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) (lt_of_le_of_ne hs (Ne.symm h))))
      have hi : a.val i = 0 := by
        rw [ha,adjointLabel, show t.comarkPairing i = 0 from z]
        simp
      obtain ⟨r,hr⟩ := a.highest_line a.alcoveVector_highest ((X).obj.ρ f a.alcoveVector)
      rw [← he,hr,map_smul,a.alcoveVector_highest.lower i n (by omega),smul_zero]
    · rw [ih _ _ he, map_zero]
      rw [map_add,map_nsmul]
      exact hb.trans (le_add_of_nonneg_right (nsmul_nonneg hs n))

theorem adjoint_top_degree (j : (X).Index)
    (hj : 2 ≤ t.signedLevel ((X).p.degree j)) : (X).p.degree j = a.degree := by
  obtain ⟨r,hr⟩ := (X).cyclic a.alcoveVector_highest.proj a.alcoveVector_highest.ne_zero
    ((X).p.basis j)
  obtain ⟨f,hf,e⟩ := a.negative_action a.alcoveVector_highest.toBoundedHighest r
  by_contra ne
  have le : t.signedLevel a.degree ≤ t.signedLevel ((X).p.degree j) := by
    change t.signedLevel (fun i => (a.val i : ℤ)) ≤ _
    rw [t.signedLevel_cast,ha,t.level_adjointLabel]
    exact hj
  have h := a.proj_beside_adjoint ha hf ((X).p.degree j) le (Ne.symm ne)
  rw [e,hr,WeightBasis.proj_basis,ite_eq_left rfl] at h
  exact (X).p.basis.ne_zero j h

end Weight
end CatLib.WZW
