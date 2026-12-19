/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:00:50 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketFamily

/-! # Simultaneous equations on a single quotient of the packet -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

variable {n r : ℕ} {S : Finset ℕ}
    {p q : S} (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
local notation "D" => packetStep (S := S) n r p q
local notation "N" => packet (n := n) r p q
variable {W : Type} [AddCommGroup W] [Module ℂ W]

open Defect
variable {B} {ι : Type} [Fintype ι] {M : S → End ℂ W}
    [FiniteDimensional ℂ B] (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
    (hr : 0 < r) (irr : B.ρ.IsIrreducible) (pq : Gap p q)
    (s : Defect.Section B) (e : Basis ι ℂ (invisible B))
local notation "L" => intertwining B p q M

def deletedValues (p q : S) (M : S → End ℂ W) : Submodule ℂ W :=
  ⨅ j : S, ⨅ (_ : j ∈ active p q), testValues M ((active p q).erase j)

omit [FiniteDimensional ℂ B] in
theorem push_value (f : L) {u : B} (hu : u ∈ localValues B p q) :
    f.val u ∈ deletedValues p q M := by
  simp only [deletedValues,localValues,Submodule.mem_iInf] at *
  intro j hj
  obtain ⟨v,h⟩ := hu j hj
  refine ⟨f.val v,fun i hi => ?_⟩
  rw [← f.property i,← map_sub]
  exact congrArg f.val (h i hi)

theorem global_le_local :
    testValues M (active p q) ≤ deletedValues p q M := by
  refine le_iInf fun j => le_iInf fun _ => ?_
  rintro _ ⟨v,h⟩
  exact ⟨v,fun i hi => h i (Finset.mem_of_mem_erase hi)⟩

variable {c : S} (qc : Gap q c) (first : ∀ i : S, p ≤ i)
include ok size hr irr pq qc first

include s e in
theorem projected_formula (lift : CanLift B p q M) :
    ∃ u : ι → B, (∀ i, (u i,e i) ∈ compatible s p q) ∧
    ∃ F : ((ι → L) × ↥(testValues M (active p q))) →ₗ[ℂ] deletedValues p q M,
      Function.Injective F ∧ ∀ t, (F t).val = (∑ i, (t.1 i).val (u i)) - t.2.val := by
  have eq (i : ι) : ∃ u : B, (u,e i) ∈ compatible s p q := by
    obtain ⟨t,ht⟩ := snd_onto s ok size hr irr pq qc first (e i)
    change t.val.2 = e i at ht
    refine ⟨t.val.1,?_⟩
    rw [← ht]
    exact t.property
  choose u hu using eq
  have loc (i) : u i ∈ localValues B p q := into_local s ok size ⟨_,hu i⟩
  choose y hy using (show ∀ i : ι, ∃ v : B, ∀ j ∈ active p q,
    B.ρ (D j) v - v = u i + s.lift (e i) (D j) from hu)
  let F : ((ι → L) × ↥(testValues M (active p q))) →ₗ[ℂ] W := {
    toFun t := (∑ i, (t.1 i).val (u i)) - t.2.val
    map_add' t t' := by simp [Finset.sum_add_distrib,add_sub_add_comm]
    map_smul' a t := by simp [smul_sub,Finset.smul_sum] }
  have mem (t) : F t ∈ deletedValues p q M :=
    Submodule.sub_mem _ (Submodule.sum_mem _ (fun i _ => push_value (t.1 i) (loc i)))
      (global_le_local t.2.property)
  refine ⟨u,hu,F.codRestrict _ mem,(injective_iff_map_eq_zero _).mpr ?_,fun _ => rfl⟩
  rintro ⟨f,t⟩ h
  have z : (∑ i, (f i).val (u i)) - t.val = 0 := congrArg Subtype.val h
  obtain ⟨v,hv⟩ := t.property
  have k : f = 0 := by
    apply family_lift ok size hr irr pq s e lift f y v
    intro j hj
    rw [hv j hj,← sub_eq_zero.mp z]
    apply Finset.sum_congr rfl
    intro i _
    apply congrArg (f i).val
    change B.ρ (D j) (y i) - s.lift (e i) (D j) - y i = u i
    rw [sub_right_comm,hy i j hj,add_sub_cancel_right]
  subst f
  exact Prod.ext rfl (Subtype.ext (by simpa using z))

include s e in
theorem projected_of_lift (lift : CanLift B p q M) :
    ∃ F : ((ι → L) × ↥(testValues M (active p q))) →ₗ[ℂ] deletedValues p q M,
      Function.Injective F := by
  obtain ⟨_,_,F,hF,_⟩ := projected_formula ok size hr irr pq s e qc first lift
  exact ⟨F,hF⟩

theorem bound_of_lift [FiniteDimensional ℂ W] (lift : CanLift B p q M) :
    finrank ℂ (invisible B) * finrank ℂ L + finrank ℂ (testValues M (active p q)) ≤
      finrank ℂ (deletedValues p q M) := by
  let := Defect.finite B ok size hr irr
  obtain ⟨t⟩ := hasSection B
  obtain ⟨F,hF⟩ := projected_of_lift ok size hr irr pq t (finBasis ℂ (invisible B)) qc first lift
  have h := LinearMap.finrank_le_finrank_of_injective hF
  simpa only [finrank_prod,finrank_pi_fintype,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,smul_eq_mul] using h

include s e in
theorem projected (onto : ∀ f : L, f ≠ 0 → Function.Surjective f.val) :
    ∃ F : ((ι → L) × ↥(testValues M (active p q))) →ₗ[ℂ] deletedValues p q M,
      Function.Injective F :=
  projected_of_lift ok size hr irr pq s e qc first (canLift_of_onto onto)

theorem projected_bound [FiniteDimensional ℂ W] (onto : ∀ f : L, f ≠ 0 → Function.Surjective f.val) :
    finrank ℂ (invisible B) * finrank ℂ L + finrank ℂ (testValues M (active p q)) ≤
      finrank ℂ (deletedValues p q M) :=
  bound_of_lift ok size hr irr pq qc first (canLift_of_onto onto)

end CatLib.Frobenius.External.Chord.PacketTest
