/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 08:46:33 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OrbitLine

/-! # Relations on a finite family of vectors at a maximal ideal

The vectors may have arbitrary complex entries. An integral row is a
relation after reduction if it has the same evaluations as some row
whose entries vanish locally. This definition also handles denominators
in the individual evaluation vectors.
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

def Reduces (P : Ideal (Zbar)) (u : J → ι → ℂ) (c : ι → (Zbar)) : Prop :=
  ∃ f : ι → ℂ, (∀ i, Vanishes P (f i)) ∧
    ∀ r, ∑ i, f i * u r i = ∑ i, (c i : ℂ) * u r i

variable {u : J → ι → ℂ} {c b : ι → integralClosure ℤ ℂ}

theorem Reduces.add (pr : P.IsPrime) (hc : Reduces P u c) (hb : Reduces P u b) :
    Reduces P u (c+b) := by
  obtain ⟨f,hf,ef⟩ := hc
  obtain ⟨g,hg,eg⟩ := hb
  refine ⟨fun i => f i + g i,fun i => (hf i).add pr (hg i),?_⟩
  intro r
  simp only [Pi.add_apply,Subalgebra.coe_add,add_mul,sum_add_distrib,ef,eg]

theorem Reduces.scale (hc : Reduces P u c) (a : Zbar) :
    Reduces P u (a • c) := by
  obtain ⟨f,hf,ef⟩ := hc
  refine ⟨fun i => (a : ℂ) * f i,fun i => (hf i).mul a.property,?_⟩
  intro r
  simp only [Pi.smul_apply,smul_eq_mul,Subalgebra.coe_mul,mul_assoc,← mul_sum,ef]

theorem Reduces.congr (pr : P.IsPrime) (hc : Reduces P u c)
    (eq : ∀ i, Ideal.Quotient.mk P (b i) = Ideal.Quotient.mk P (c i)) : Reduces P u b := by
  have d : Reduces P u (b-c) := by
    refine ⟨fun i => ((b-c) i : ℂ),fun i => ?_,fun _ => rfl⟩
    refine ⟨1,fun m => pr.ne_top (P.eq_top_of_isUnit_mem m isUnit_one),_,
      show (b-c) i ∈ P from Ideal.Quotient.eq_zero_iff_mem.mp ?_,by simp⟩
    rw [Pi.sub_apply,map_sub,eq,sub_self]
  simpa using d.add pr hc

variable [P.IsMaximal]

def reducedRelations (P : Ideal (Zbar)) [P.IsMaximal] (u : J → ι → ℂ) :
    Submodule ((Zbar) ⧸ P) (ι → ((Zbar) ⧸ P)) where
  carrier := {r | ∃ c, Reduces P u c ∧ ∀ i, Ideal.Quotient.mk P (c i) = r i}
  zero_mem' := by
    refine ⟨0,⟨fun _ => 0,fun _ => Vanishes.zero (Ideal.IsMaximal.isPrime inferInstance),
      fun _ => by simp⟩,fun _ => by simp⟩
  add_mem' := by
    rintro r t ⟨c,hc,e⟩ ⟨b,hb,g⟩
    exact ⟨_,hc.add (Ideal.IsMaximal.isPrime inferInstance) hb,fun i => by
      rw [Pi.add_apply,map_add,e,g,Pi.add_apply]⟩
  smul_mem' := by
    rintro a r ⟨c,hc,e⟩
    obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨_,hc.scale z,fun i => by simp only [Pi.smul_apply,smul_eq_mul,map_mul,e]⟩

theorem reduced_iff : (fun i => Ideal.Quotient.mk P (c i)) ∈ reducedRelations P u ↔ Reduces P u c := by
  constructor
  · rintro ⟨b,hb,e⟩
    exact hb.congr (Ideal.IsMaximal.isPrime inferInstance) (fun i => (e i).symm)
  exact fun h => ⟨c,h,fun _ => rfl⟩

abbrev reductionMap (P : Ideal (Zbar)) [P.IsMaximal] (u : J → ι → ℂ) :=
  (reducedRelations P u).mkQ

theorem lift_reduction (P : Ideal (Zbar)) [P.IsMaximal] (u : J → ι → ℂ)
    (z : (ι → ((Zbar) ⧸ P)) ⧸ reducedRelations P u) :
    ∃ c : ι → (Zbar), reductionMap P u (fun i => Ideal.Quotient.mk P (c i)) = z := by
  obtain ⟨r,hr⟩ := (reducedRelations P u).mkQ_surjective z
  choose c hc using fun i => Ideal.Quotient.mk_surjective (r i)
  exact ⟨c,by rw [show (fun i => Ideal.Quotient.mk P (c i)) = r from funext hc]; exact hr⟩

theorem reduction_kernel :
    reductionMap P u (fun i => Ideal.Quotient.mk P (c i)) = 0 ↔ Reduces P u c := by
  rw [← reduced_iff,← LinearMap.mem_ker,reductionMap,Submodule.ker_mkQ]

omit [P.IsMaximal] in
theorem Reduces.combine [Fintype J] (h : Reduces P u c) (w : J → ℂ) :
    ∃ f : ι → ℂ, (∀ i, Vanishes P (f i)) ∧
    ∑ i, f i * (∑ r, w r * u r i) = ∑ i, (c i : ℂ) * (∑ r, w r * u r i) := by
  obtain ⟨f,hf,e⟩ := h
  refine ⟨f,hf,?_⟩
  simp only [mul_sum]
  rw [sum_comm,sum_comm (s := (univ : Finset ι)) (t := (univ : Finset J))
    (f := fun i r => (c i : ℂ) * (w r * u r i))]
  apply sum_congr rfl
  intro r _
  simp_rw [mul_left_comm _ (w r)]
  rw [← mul_sum,← mul_sum,e]

variable [Fintype J] {γ : Type*} [Fintype γ]

/-- To test a combination of the evaluation vectors it suffices to
test arbitrary integral lifts of generators of the residue quotient. -/
theorem reduction_detects (P : Ideal (Zbar)) [P.IsMaximal]
    (u : J → ι → ℂ) (E : γ → ι → (Zbar))
    (gen : ∀ i : ι, ∃ a : γ → ((Zbar) ⧸ P), reductionMap P u (Pi.single i 1) =
      ∑ t, a t • reductionMap P u (fun j => Ideal.Quotient.mk P (E t j)))
    (w : J → ℂ) (zero : ∀ t, ∑ j, (E t j : ℂ) * (∑ r, w r * u r j) = 0) :
    ∀ j, ∑ r, w r * u r j = 0 := by
  let v := fun i => ∑ r, w r * u r i
  have all : ∀ j ∈ univ, v j ∈ (⊥ : Submodule ℚ ℂ) := by
    apply local_elimination (H := ⊤) (Ideal.IsMaximal.isPrime inferInstance : P.IsPrime) _
      (by intro t _ z hz; rw [show z = 0 by simpa using hz,mul_zero]; exact Submodule.zero_mem _)
    intro i _
    obtain ⟨a,eq⟩ := gen i
    choose h hh using fun t => Ideal.Quotient.mk_surjective (a t)
    let c := fun j => (if j = i then 1 else 0 : Zbar) - ∑ t, h t * E t j
    have red : Reduces P u c := by
      apply reduction_kernel.mp
      have e : (fun j => Ideal.Quotient.mk P (c j)) = Pi.single i 1 -
          ∑ t, a t • (fun j => Ideal.Quotient.mk P (E t j)) := by
        ext j
        simp only [c,map_sub,map_sum,map_mul,hh,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,
          smul_eq_mul,Pi.single_apply]
        split <;> simp
      rw [e,map_sub,map_sum,sub_eq_zero,eq]
      simp only [map_smul]
    obtain ⟨f,hf,g⟩ := red.combine w
    refine ⟨f,fun j _ => ⟨trivial,hf j⟩,?_⟩
    change (∑ j, f j * v j) = ∑ j, (c j : ℂ) * v j at g
    rw [g]
    have ev : ∑ j, (∑ t, (h t : ℂ) * (E t j : ℂ)) * v j = 0 := by
      simp only [sum_mul,mul_assoc]
      rw [sum_comm]
      exact sum_eq_zero fun t _ => by rw [← mul_sum,show ∑ j, (E t j : ℂ)*v j = 0 from zero t,mul_zero]
    have val (j : ι) : (c j : ℂ) = (if j = i then 1 else 0) -
        ∑ t, (h t : ℂ) * (E t j : ℂ) := by
      change (Zbar).val (c j) = _
      simp only [c,map_sub,map_sum,map_mul]
      split <;> simp
    simp only [val,sub_mul,sum_sub_distrib,ev]
    simp [ite_mul]
  intro j
  simpa only [v,Submodule.mem_bot] using all j (mem_univ j)


attribute [local instance] Ideal.Quotient.field

theorem reduction_independent (P : Ideal (Zbar)) [P.IsMaximal]
    (ind : LinearIndependent ℂ u) (E : γ → ι → (Zbar))
    (gen : ∀ i : ι, ∃ a : γ → ((Zbar) ⧸ P), reductionMap P u (Pi.single i 1) =
      ∑ t, a t • reductionMap P u (fun j => Ideal.Quotient.mk P (E t j))) :
    LinearIndependent ℂ (fun r => fun t => ∑ j, (E t j : ℂ)*u r j) := by
  apply Fintype.linearIndependent_iff.mpr
  intro w rel
  have z (t : γ) : ∑ j, (E t j : ℂ) * (∑ r, w r * u r j) = 0 := by
    simp only [mul_sum]
    rw [sum_comm]
    have e := congrFun rel t
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,mul_sum] at e
    simp_rw [mul_left_comm _ (w _)]
    exact e
  refine Fintype.linearIndependent_iff.mp ind w ?_
  ext j
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using
    reduction_detects P u E gen w z j

theorem reduction_rank (P : Ideal (Zbar)) [P.IsMaximal]
    (ind : LinearIndependent ℂ u) :
    Fintype.card J ≤ finrank ((Zbar) ⧸ P) ((ι → ((Zbar) ⧸ P)) ⧸ reducedRelations P u) := by
  let e := Module.finBasis ((Zbar) ⧸ P) ((ι → ((Zbar) ⧸ P)) ⧸ reducedRelations P u)
  choose E hE using fun t => lift_reduction P u (e t)
  have li := reduction_independent P ind E (fun i => by
    refine ⟨fun t => e.repr (reductionMap P u (Pi.single i 1)) t,?_⟩
    simp only [hE,e.sum_repr])
  simpa only [Module.finrank_pi,Fintype.card_fin] using li.fintype_card_le_finrank

theorem reduction_bound (P : Ideal (Zbar)) [P.IsMaximal]
    (ind : LinearIndependent ℂ u) :
    Fintype.card J + finrank ((Zbar) ⧸ P) (reducedRelations P u) ≤ Fintype.card ι := by
  have h := (reducedRelations P u).finrank_quotient_add_finrank
  rw [Module.finrank_pi] at h
  exact (Nat.add_le_add (reduction_rank P ind) (le_refl _)).trans_eq h

end CatLib.Frobenius.Tower.OrbitDegree
