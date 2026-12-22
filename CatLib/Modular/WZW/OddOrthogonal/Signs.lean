/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 23:21:04 +08:00
-/
module

public import CatLib.Modular.WZW.OddOrthogonal.Vector

/-! # Signs of the three crossing eigenvalues -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.OrthogonalDiagram
open YoungDiagram CategoryTheory MonoidalCategory FusionCenter BraidTower TensorLink
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable {C : Type*} [Category.{0} C] [BraidedFusionCategory ℂ C]
local notation "L" => SimpleClass C
local notation "o" => fusionUnitClass (C:=C) ℂ
variable {n m : ℕ} {x i j k z : SimpleClass C} {a b c d : YoungDiagram}
variable {r : RibbonStructure C} {g : Graph n x} {w s : ℂ}
variable {q D : ℂ}
open Complex
open scoped ComplexConjugate
local notation "T" => twistScalar ℂ r
local notation "d" => ribbonSimpleDimension r
local notation "X" => SimpleClass.rep x
open Category MonoidalLinear Limits
namespace VectorData

/-- The local data determining the skein relation, independent of the
rest of the graph and the rank. -/
structure Channels (x : SimpleClass C) (r : RibbonStructure C) (q D : ℂ) : Prop where
  returns : Edge x.rep x (o)
  mult : ∀ j i : SimpleClass C, fusionMultiplicity ℂ j.rep x.rep i.rep ≤ 1
  twist : twistScalar ℂ r x = I
  dim : ribbonSimpleDimension r x = D
  norm : ‖q‖ = 1
  nonreal : q^2 ≠ -1
  loop : (q - q⁻¹) * (D - 1) = 2*I
  nontrivial : D ≠ -1
  oriented : ∃ i j : L, i ≠ (o) ∧ j ≠ (o) ∧ i ≠ j ∧
    twistScalar ℂ r i = (I*q)^2 ∧ twistScalar ℂ r j = (-I*q⁻¹)^2 ∧
    ∀ l : L, Edge x.rep x l ↔ l = (o) ∨ l = i ∨ l = j

theorem channels (V : VectorData n x r q D w s) : Channels x r q D :=
  ⟨V.returns,V.mult,V.twist,V.dim,V.norm,V.nonreal,V.loop,V.nontrivial,V.oriented⟩

namespace Channels
variable (V : Channels x r q D)
include V in
theorem q_ne : q ≠ 0 := norm_ne_zero_iff.mp (by rw [V.norm]; exact one_ne_zero)


include V

theorem d_ne : D ≠ 0 := V.dim ▸ ribbonSimpleDimension_ne_zero r x

theorem distinct : I*q ≠ -I*q⁻¹ := by
  intro h
  apply V.nonreal
  apply mul_left_cancel₀ I_ne_zero
  rw [sq,← mul_assoc,h,mul_assoc,inv_mul_cancel₀ V.q_ne]
  ring

theorem signs {u v y A B : ℂ} (hu : u^2 = 1) (hv : v^2 = (I*q)^2)
    (hy : y^2 = (-I*q⁻¹)^2) (ha : conj A = A) (hb : conj B = B)
    (sum : 1 + A + B = D^2) (tr : u + v*A + y*B = -D) :
    u = 1 ∧ v = I*q ∧ y = -I*q⁻¹ := by
  let := SimpleClass.fintype ℂ C
  have unit : u = 1 ∨ u = -1 := sq_eq_sq_iff_eq_or_eq_neg.mp (by simpa using hu)
  have af : conj u = u := by rcases unit with rfl|rfl <;> simp
  have df : conj D = D := by rw [← V.dim,ribbonSimpleDimension_real]
  have eq := congrArg (fun t : ℂ => conj t) tr
  simp only [map_add,map_mul,map_neg,ha,hb,af,df] at eq
  have v₁ : conj (I*q) = -I*q⁻¹ := by rw [map_mul,conj_I,inv_eq_conj V.norm]
  have v₂ : conj (-I*q⁻¹) = I*q := by rw [← v₁,conj_conj]
  have main : (I*q + -I*q⁻¹)*(A+B) = -2*(D+1) := by
    rw [show A+B = (D-1)*(D+1) by linear_combination sum,
      show I*q + -I*q⁻¹ = I*(q-q⁻¹) by ring,← mul_assoc,mul_assoc I,V.loop]
    linear_combination 2 * (D+1) * I_sq
  have non : (I*q - -I*q⁻¹)*(A+B) ≠ 0 := by
    refine mul_ne_zero (sub_ne_zero.mpr V.distinct) ?_
    intro z
    rw [z,mul_zero] at main
    exact V.nontrivial (by linear_combination main/2)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hv with rfl|rfl <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy with rfl|rfl <;>
    simp only [map_neg,v₁,v₂] at eq
  · exact ⟨by linear_combination (tr+eq-main)/2,rfl,rfl⟩
  · exact (non (by linear_combination tr-eq)).elim
  · exact (non (by linear_combination eq-tr)).elim
  rcases unit with rfl|rfl
  · exact (V.nontrivial (by linear_combination (tr+eq+main)/4)).elim
  exact (V.d_ne (by linear_combination (tr+eq+main)/4)).elim

def OnLine (x j : SimpleClass C) (z : ℂ) : Prop :=
  ∀ f : j.rep ⟶ x.rep ⊗ x.rep, f ≫ (I • (β_ x.rep x.rep).hom) = z • f

private theorem on_all (j : L) : ∃ z, OnLine x j z ∧ (Edge X x j → z^2 = T j) := by
  by_cases h : Edge X x j
  · obtain ⟨f,n⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (occurs_iff.mp h)
    have e : Module.finrank ℂ (j.rep ⟶ X ⊗ X) = 1 :=
      le_antisymm (V.mult _ _) (occurs_iff.mp h)
    have span := (finrank_eq_one_iff_of_nonzero' f n).mp e
    obtain ⟨c,hc⟩ := span (f ≫ (I • (β_ X X).hom))
    refine ⟨c,?_,fun _ => smul_left_injective ℂ n ?_⟩
    · intro u
      obtain ⟨l,rfl⟩ := span u
      rw [Linear.smul_comp,← hc,smul_comm]
    have sq := channelCrossing_sq ℂ r x j f
    change (f ≫ (T x • (β_ X X).hom)) ≫ (T x • (β_ X X).hom) = _ at sq
    rwa [V.twist,← hc,Linear.smul_comp,← hc,smul_smul,← pow_two] at sq
  refine ⟨0,fun f => ?_,fun hh => (h hh).elim⟩
  have e : f = 0 := by by_contra n; exact h (occurs_of_in n)
  simp [e]

theorem spectrum : OnLine x (o) 1 ∧ ∀ j, Edge X x j → j ≠ (o) →
    OnLine x j (I*q) ∨ OnLine x j (-I*q⁻¹) := by
  let := SimpleClass.fintype ℂ C
  obtain ⟨i,j,hi,hj,ne,ti,tj,supp⟩ := V.oriented
  have reduce (v : L → ℂ) :
      ∑ l : L, (fusionMultiplicity ℂ X X l.rep : ℂ) * v l = v (o) + v i + v j := by
    have eq (l : L) : (fusionMultiplicity ℂ X X l.rep : ℂ) * v l =
        (if l = (o) then v (o) else 0) + (if l = i then v i else 0) + (if l = j then v j else 0) := by
      have h : 0 < fusionMultiplicity ℂ X X l.rep ↔ l = (o) ∨ l = i ∨ l = j :=
        occurs_iff.symm.trans (supp l)
      by_cases p : 0 < fusionMultiplicity ℂ X X l.rep
      · rw [le_antisymm (V.mult _ _) p]
        rcases h.mp p with rfl|rfl|rfl <;> simp [hi,hj,ne,Ne.symm hi,Ne.symm hj,Ne.symm ne]
      simp [Nat.eq_zero_of_not_pos p,(not_or.mp (mt h.mpr p)).1,
        (not_or.mp (not_or.mp (mt h.mpr p)).2).1,(not_or.mp (not_or.mp (mt h.mpr p)).2).2]
    simp_rw [eq,Finset.sum_add_distrib]
    simp
  have du : d (o) = 1 := ribbonDimension_vacuum_over ℂ r
  have dim : 1 + d i + d j = D^2 := by
    have h := sMatrix_product r (o) x x
    rw [sMatrix_swap,sMatrix_vacuum_over] at h
    simp_rw [sMatrix_swap r _ (o),sMatrix_vacuum_over] at h
    change d x * d x = ∑ l : L, _ * d l * d (o) at h
    simp only [du,mul_one,reduce] at h
    rw [V.dim,← sq] at h
    exact h.symm
  choose z hz hs using V.on_all
  have e := twist_sq_dimension ℂ r x
  have tr (l : L) : LinearMap.trace ℂ _ (channelCrossing ℂ r x l) =
      z l * fusionMultiplicity ℂ X X l.rep := by
    have eq : channelCrossing ℂ r x l = z l • LinearMap.id := by
      ext f
      change f ≫ (T x • (β_ X X).hom) = z l • f
      rw [V.twist]
      exact hz l f
    rw [eq,map_smul,LinearMap.trace_id,smul_eq_mul]
    rfl
  simp_rw [tr] at e
  have trace : z (o) + z i * d i + z j * d j = -D := by
    have h := reduce (fun l => z l * d l)
    rw [du,mul_one] at h
    rw [← h,← V.dim,← neg_one_mul,← I_sq,← V.twist]
    refine Eq.trans ?_ e.symm
    apply Finset.sum_congr rfl
    intro l _
    change _ = d l * _
    ring
  obtain ⟨p,u,v⟩ := V.signs ((hs _ V.returns).trans (twistScalar_vacuum_over ℂ r))
    ((hs _ ((supp i).mpr (by simp))).trans ti) ((hs _ ((supp j).mpr (by simp))).trans tj)
    (ribbonSimpleDimension_real r i) (ribbonSimpleDimension_real r j) dim trace
  refine ⟨p ▸ hz _,?_⟩
  intro l el nl
  rcases ((supp l).mp el).resolve_left nl with rfl|rfl
  · exact .inl (u ▸ hz _)
  exact .inr (v ▸ hz _)

end Channels

open Channels
variable (V : VectorData n x r q D w s)
include V in
theorem spectrum : OnLine x (o) 1 ∧ ∀ j, Edge X x j → j ≠ (o) →
    OnLine x j (I*q) ∨ OnLine x j (-I*q⁻¹) := V.channels.spectrum

end VectorData
end CatLib.WZW.OrthogonalDiagram
