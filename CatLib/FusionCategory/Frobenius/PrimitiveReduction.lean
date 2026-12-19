/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 08:52:18 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.ReducedRelations

/-! # Lifting reduced relations to exact relations

In a finite family of algebraic integers choose a coefficient of
least valuation and normalize the row without changing its kernel.
-/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Tower.OrbitDegree
open Finset Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

local notation "Zbar" => integralClosure ℤ ℂ
variable {P : Ideal (integralClosure ℤ ℂ)} {ι J : Type*} [Fintype ι]

open Residue
attribute [local instance] Ideal.Quotient.field

omit [Fintype ι] in
private theorem common_divisor {R : Type*} [CommRing R] [IsDedekindDomain R]
    {Q : Ideal R} (pr : Q.IsPrime) (c : ι → R) {i : ι} (nz : c i ≠ 0) (S : Finset ι) :
    ∃ j, c j ≠ 0 ∧ ∃ a ∉ Q, ∀ t ∈ S, c j ∣ a * c t := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨i,nz,1,fun h => pr.ne_top (Q.eq_top_of_isUnit_mem h isUnit_one),by simp⟩
  | @insert k S _ ih =>
    obtain ⟨j,hj,a,ha,all⟩ := ih
    by_cases ok : ∃ u ∉ Q, c j ∣ u * c k
    · obtain ⟨u,hu,div⟩ := ok
      refine ⟨j,hj,a*u,fun h => (pr.mem_or_mem h).elim ha hu,?_⟩
      intro t ht
      rcases mem_insert.mp ht with rfl | ht
      · rw [mul_assoc]
        exact dvd_mul_of_dvd_right div _
      rw [mul_comm a,mul_assoc]
      exact dvd_mul_of_dvd_right (all t ht) _
    have hk : c k ≠ 0 := fun h => ok ⟨1,fun m => pr.ne_top (Q.eq_top_of_isUnit_mem m isUnit_one),
      by rw [h,mul_zero]; exact dvd_zero _⟩
    obtain ⟨u,hu,v,_,e⟩ := local_fraction pr.ne_top hk
      (b := c j) (fun t h => by_contra fun ht => ok ⟨t,ht,h⟩)
    refine ⟨k,hk,u*a,fun h => (pr.mem_or_mem h).elim hu ha,?_⟩
    intro t ht
    rcases mem_insert.mp ht with rfl | ht
    · exact dvd_mul_left _ _
    obtain ⟨w,ew⟩ := all t ht
    exact ⟨v*w,by rw [mul_assoc,ew,← mul_assoc,e,mul_assoc]⟩

theorem normalize_row (pr : P.IsPrime) {c : ι → (Zbar)} {i : ι} (nz : c i ≠ 0) :
    ∃ (u v : Zbar) (r : ι → Zbar), u ≠ 0 ∧ (∃ j, r j ∉ P) ∧ ∀ t, u * r t = v * c t := by
  let w := fun j => (c j : ℂ)
  have int : ∀ i, IsIntegral ℤ (w i) := fun j => (c j).property
  let E := Residue.field w
  let : NumberField E := numberField w int
  let f := algebraicEmbedding E
  let a := lift w int
  have eq (j : ι) : f (a j) = c j := Subtype.ext (lift_val w int j)
  have no (j : ι) : c j ≠ 0 → a j ≠ 0 := fun h he => h (by rw [← eq,he,map_zero])
  obtain ⟨j,hj,b,hb,div⟩ := common_divisor (Ideal.comap_isPrime f P) a (no i nz) univ
  choose r hr using fun t => div t (mem_univ t)
  have e : r j = b := mul_left_cancel₀ hj ((hr j).symm.trans (mul_comm ..))
  refine ⟨f (a j),f b,fun t => f (r t),?_,⟨j,by dsimp only; rw [e]; exact hb⟩,?_⟩
  · intro h
    apply hj
    apply injective E
    rw [map_zero]
    exact congrArg Subtype.val h
  intro t
  rw [← map_mul,← hr,map_mul,eq]


variable [Fintype J] [P.IsMaximal]
local notation "κ" => ((Zbar) ⧸ P)
local notation "π" => Ideal.Quotient.mk P

/-- Any quotient that kills the integral dependencies of a family
has dimension at most the size of the family. -/
theorem exact_rank_le (u : J → ι → (Zbar)) (S : Submodule (κ) (ι → κ))
    (kill : ∀ c : ι → Zbar, (∀ r, ∑ i, c i * u r i = 0) →
      S.mkQ (fun i => π (c i)) = 0) :
    finrank (κ) ((ι → κ) ⧸ S) ≤ Fintype.card J := by
  let e := Module.finBasis (κ) ((ι → κ) ⧸ S)
  have lift (t : Fin (finrank (κ) ((ι → κ) ⧸ S))) :
      ∃ c : ι → (Zbar), S.mkQ (fun i => π (c i)) = e t := by
    obtain ⟨r,hr⟩ := S.mkQ_surjective (e t)
    choose c hc using fun i => Ideal.Quotient.mk_surjective (r i)
    exact ⟨c,by rw [show (fun i => π (c i)) = r from funext hc]; exact hr⟩
  choose E hE using lift
  let v := fun t => fun r => ∑ i, E t i * u r i
  have li : LinearIndependent (Zbar) v := by
    apply Fintype.linearIndependent_iff.mpr
    intro w rel t
    by_contra ne
    obtain ⟨a,b,h,an,⟨j,hj⟩,eq⟩ := normalize_row
      (Ideal.IsMaximal.isPrime inferInstance : P.IsPrime) ne
    have z (r : J) : ∑ i, (∑ t, h t * E t i) * u r i = 0 := by
      have g := congrFun rel r
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at g
      apply mul_left_cancel₀ an
      rw [mul_zero]
      simp only [sum_mul,mul_assoc]
      rw [sum_comm (s := (univ : Finset ι)) (t := univ) (f := fun i t => h t * (E t i * u r i))]
      simp only [← mul_sum]
      calc
        _ = ∑ t, a * h t * v t r := by simp only [mul_sum,v,mul_assoc]
        _ = 0 := by simp only [eq,mul_assoc,← mul_sum,g,mul_zero]
    have red := kill _ z
    have ev : (fun i => π (∑ t, h t * E t i)) =
        ∑ t, π (h t) • (fun i => π (E t i)) := by
      ext i
      simp only [Finset.sum_apply,Pi.smul_apply,map_sum,map_mul,smul_eq_mul]
    rw [ev,map_sum] at red
    simp only [map_smul,hE] at red
    exact hj (Ideal.Quotient.eq_zero_iff_mem.mp
      (Fintype.linearIndependent_iff.mp e.linearIndependent (fun t => π (h t)) red j))
  simpa only [Module.finrank_pi,Fintype.card_fin] using li.fintype_card_le_finrank


variable (P) in
def exactRelations (u : J → ι → ℂ) : Submodule (κ) (ι → κ) where
  carrier := {v | ∃ c : ι → Zbar, (∀ r, ∑ i, (c i : ℂ) * u r i = 0) ∧ ∀ i, π (c i) = v i}
  zero_mem' := ⟨0,fun _ => by simp,fun _ => by simp⟩
  add_mem' := by
    rintro v w ⟨c,hc,e⟩ ⟨b,hb,g⟩
    refine ⟨c+b,fun r => ?_,fun i => ?_⟩
    · simp only [Pi.add_apply,Subalgebra.coe_add,add_mul,sum_add_distrib,hc,hb,add_zero]
    rw [Pi.add_apply,map_add,e,g,Pi.add_apply]
  smul_mem' := by
    rintro a v ⟨c,hc,e⟩
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective a
    refine ⟨z • c,fun r => ?_,fun i => ?_⟩
    · simp only [Pi.smul_apply,smul_eq_mul,Subalgebra.coe_mul,mul_assoc,← mul_sum,hc,mul_zero]
    simp only [Pi.smul_apply,smul_eq_mul,map_mul,e]

variable {u : J → ι → ℂ}

omit [Fintype J] in
theorem exact_le_reduced : exactRelations P u ≤ reducedRelations P u := by
  rintro v ⟨c,hc,e⟩
  exact ⟨c,⟨fun _ => 0,fun _ => Vanishes.zero (Ideal.IsMaximal.isPrime inferInstance),
    fun r => by rw [hc]; simp⟩,e⟩

theorem exact_rank (hu : ∀ r i, IsIntegral ℤ (u r i)) :
    finrank (κ) ((ι → κ) ⧸ exactRelations P u) ≤ Fintype.card J := by
  refine exact_rank_le (fun r i => ⟨_,hu r i⟩) _ ?_
  intro c hc
  rw [← LinearMap.mem_ker,Submodule.ker_mkQ]
  refine ⟨c,fun r => ?_,fun i => rfl⟩
  simpa only [map_sum,map_mul,map_zero] using! congrArg (Zbar).val (hc r)

/-- The residue quotient has exactly the dimension of the original family.
Every locally vanishing evaluation row lifts to an exact dependency. -/
theorem reduction_exact (ind : LinearIndependent ℂ u) (hu : ∀ r i, IsIntegral ℤ (u r i)) :
    reducedRelations P u = exactRelations P u ∧
    finrank (κ) ((ι → κ) ⧸ reducedRelations P u) = Fintype.card J := by
  have le : exactRelations P u ≤ reducedRelations P u := exact_le_reduced
  have h := Submodule.finrank_mono le
  have lo := reduction_rank P ind
  have hi := exact_rank (P := P) hu
  have e := (exactRelations P u).finrank_quotient_add_finrank
  have f := (reducedRelations P u).finrank_quotient_add_finrank
  exact ⟨(Submodule.eq_of_le_of_finrank_le le (by omega)).symm,by omega⟩

end CatLib.Frobenius.Tower.OrbitDegree
