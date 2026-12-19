/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:11:02 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketSharedValue
public import CatLib.FusionCategory.Frobenius.PacketProductRank

/-! # The shared values retain the full multiplicity of every missed class -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {n r : ℕ} {S : Finset ℕ}
    {l p q c : S} (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
local notation "D" => packetStep (S := S) n r p q
local notation "N" => packet (n := n) r p q
local notation "T" => bothEnds (S := S) n r
open Defect

variable {W : Type} [AddCommGroup W] [Module ℂ W]
    {M : S → End ℂ W}
local notation "L" => intertwining B p q M

def sharedSpan (l p q c : S) (M : S → End ℂ W) :=
  ⨆ f : intertwining B p q M, (sharedValues B l p q c).map
    ((testValues M (active p q)).mkQ.comp f.val)

variable {B} [FiniteDimensional ℂ B] (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
    (hr : 0 < r) (irr : B.ρ.IsIrreducible) (pq : Gap p q) (qc : Gap q c)
    (first : ∀ i : S, p ≤ i) (last : ∀ i : S, i ≤ l)
include ok size hr irr pq qc first last

theorem shared_embedding {ι X : Type} [Fintype ι] [AddCommGroup X] [Module ℂ X]
    (s : Defect.Section B) (e : Basis ι ℂ (invisible B))
    (lift : CanLift B p q M) (J : X →ₗ[ℂ] L) (inj : Function.Injective J)
    (Z : Submodule ℂ (W ⧸ testValues M (active p q)))
    (land : ∀ x : X, ∀ u ∈ sharedValues B l p q c,
      (testValues M (active p q)).mkQ ((J x).val u) ∈ Z) :
    ∃ F : (ι → X) →ₗ[ℂ] Z, Function.Injective F := by
  choose x hx using fun i => witness s ok size hr irr (e.ne_zero i)
  choose u hu y hy using fun i => with_shared (hx i) pq qc first last
  let C := testValues M (active p q)
  let F : (ι → X) →ₗ[ℂ] W := {
    toFun f := ∑ i, (J (f i)).val (u i)
    map_add' f g := by simp [Finset.sum_add_distrib]
    map_smul' a f := by simp [Finset.smul_sum] }
  have mem (f : ι → X) : C.mkQ (F f) ∈ Z := by
    change C.mkQ (∑ i, (J (f i)).val (u i)) ∈ _
    rw [map_sum]
    exact Submodule.sum_mem _ fun i _ => land (f i) (u i) (hu i)
  refine ⟨(C.mkQ.comp F).codRestrict _ mem,(injective_iff_map_eq_zero _).mpr ?_⟩
  intro f hf
  have zero : C.mkQ (F f) = 0 := congrArg Subtype.val hf
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at zero
  obtain ⟨v,hv⟩ := zero
  have eq : (fun i => J (f i)) = 0 := by
    apply family_lift ok size hr irr pq s e lift _ y v
    intro j hj
    rw [hv j hj]
    change _ = ∑ i, (J (f i)).val (u i)
    refine Finset.sum_congr rfl fun i _ => congrArg (J (f i)).val ?_
    change B.ρ (D j) (y i) - s.lift (e i) (D j) - y i = u i
    rw [sub_right_comm,hy i j hj,add_sub_cancel_right]
  exact funext fun i => inj ((congrFun eq i).trans (map_zero J).symm)

theorem shared_rank [FiniteDimensional ℂ W] {X : Type} [AddCommGroup X] [Module ℂ X]
    [FiniteDimensional ℂ X] (lift : CanLift B p q M) (J : X →ₗ[ℂ] L)
    (inj : Function.Injective J) (Z : Submodule ℂ (W ⧸ testValues M (active p q)))
    (land : ∀ x : X, ∀ u ∈ sharedValues B l p q c,
      (testValues M (active p q)).mkQ ((J x).val u) ∈ Z) :
    finrank ℂ (invisible B) * finrank ℂ X ≤ finrank ℂ Z := by
  let := Defect.finite B ok size hr irr
  obtain ⟨s⟩ := hasSection B
  obtain ⟨F,hF⟩ := shared_embedding ok size hr irr pq qc first last s
    (finBasis ℂ (invisible B)) lift J inj Z land
  have h := LinearMap.finrank_le_finrank_of_injective hF
  simpa only [finrank_pi_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul] using h

theorem shared_bound [FiniteDimensional ℂ W] (lift : CanLift B p q M) :
    finrank ℂ (invisible B) * finrank ℂ L ≤ finrank ℂ (sharedSpan B l p q c M) := by
  apply shared_rank ok size hr irr pq qc first last lift LinearMap.id Function.injective_id
  intro f v hv
  let A := fun g : L => (sharedValues B l p q c).map
    ((testValues M (active p q)).mkQ.comp g.val)
  exact (le_iSup A f) (show _ ∈ A f from ⟨v,hv,rfl⟩)

end CatLib.Frobenius.External.Chord.PacketTest
