/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:55:00 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketSides

/-! # Independence of projected corrections modulo global changes -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {n r : ℕ} {S : Finset ℕ}
    {p q : S} (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
local notation "D" => packetStep (S := S) n r p q
local notation "N" => packet (n := n) r p q
local notation "T" => bothEnds (S := S) n r
open Defect
variable {W : Type} [AddCommGroup W] [Module ℂ W]

variable {B} {M : S → End ℂ W} {c : S} {ι : Type} [Fintype ι]
local notation "L" => intertwining B p q M

private theorem sum_delta (b : ι → cocycles₁ B) (z : ι → B) (v : ι → B × B)
    (f : ι → L) (j : S)
    (fix : ∀ i, transform (b i) (D j) (z i + side c p q j (v i)) =
      z i + side c p q j (v i)) :
    let u := ∑ i, ((f i).val.prodMap (f i).val) (v i)
    ∑ i, (f i).val (transform (b i) (D j) (z i) - z i) =
      -(M j (side c p q j u) - side c p q j u) := by
  intro u
  unfold u
  rw [map_sum,map_sum,← Finset.sum_sub_distrib,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [step_delta (b i) _ _ _ (fix i),map_neg,map_sub,(f i).property j,side_map]

def projectedSectors (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
    (c p q : S) (M : S → End ℂ W) :=
  ⨆ f : intertwining B p q M, (sectors B c p q).map
    ((adjustable c p q M).mkQ.comp (f.val.prodMap f.val))

variable [FiniteDimensional ℂ B] (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
    (hr : 0 < r) (irr : B.ρ.IsIrreducible) (pq : Gap p q) (hc : c ∈ active p q)
    (s : Defect.Section B) (e : Basis ι ℂ (invisible B))

include ok size hr irr pq hc

include s e in
theorem sector_embedding {X : Type} [AddCommGroup X] [Module ℂ X]
    (lift : CanLift B p q M) (J : X →ₗ[ℂ] L) (inj : Function.Injective J)
    (Z : Submodule ℂ ((W × W) ⧸ adjustable c p q M))
    (land : ∀ (x : X) (v : B × B), v ∈ sectors B c p q →
      (adjustable c p q M).mkQ ((J x).val.prodMap (J x).val v) ∈ Z) :
    ∃ F : (ι → X) →ₗ[ℂ] Z, Function.Injective F := by
  have sol (i : ι) : ∃ z : B, ∃ v ∈ sectors B c p q, ∀ j : S,
      transform (s.lift (e i)) (D j) (z + side c p q j v) = z + side c p q j v := by
    obtain ⟨x,w⟩ := witness s ok size hr irr (e.ne_zero i)
    exact split_solution w (.inl pq) hc
  choose z v hv hz using sol
  let P := adjustable c p q M
  let F : (ι → L) →ₗ[ℂ] W × W := {
    toFun f := ∑ i, ((f i).val.prodMap (f i).val) (v i)
    map_add' f g := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => rfl
    map_smul' a f := by
      change _ = a • ∑ i, ((f i).val.prodMap (f i).val) (v i)
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => rfl }
  let inc : (ι → X) →ₗ[ℂ] (ι → L) := {
    toFun f i := J (f i)
    map_add' f g := funext fun i => map_add J (f i) (g i)
    map_smul' a f := funext fun i => map_smul J a (f i) }
  have mem (f : ι → X) : P.mkQ (F (inc f)) ∈ Z := by
    change P.mkQ (∑ i, (((inc f) i).val.prodMap ((inc f) i).val) (v i)) ∈ _
    rw [map_sum]
    exact Submodule.sum_mem _ fun i _ => land (f i) (v i) (hv i)
  refine ⟨(P.mkQ.comp (F.comp inc)).codRestrict _ mem,(injective_iff_map_eq_zero _).mpr ?_⟩
  intro g h
  let f := inc g
  suffices f = 0 from funext fun i => inj ((congrFun this i).trans (map_zero J).symm)
  have eq : P.mkQ (F f) = 0 := congrArg Subtype.val h
  rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero] at eq
  obtain ⟨t,ht⟩ := eq
  apply family_lift ok size hr irr pq s e lift f z (-t)
  intro j hj
  have a := sum_delta (fun i => s.lift (e i)) z v f j (fun i => hz i j)
  refine a.trans ?_
  change -(M j (side c p q j (F f)) - side c p q j (F f)) = _
  rw [ht j hj,map_neg]
  abel

theorem sector_rank [FiniteDimensional ℂ W] {X : Type} [AddCommGroup X] [Module ℂ X]
    [FiniteDimensional ℂ X] (lift : CanLift B p q M) (J : X →ₗ[ℂ] L)
    (inj : Function.Injective J) (Z : Submodule ℂ ((W × W) ⧸ adjustable c p q M))
    (land : ∀ (x : X) (v : B × B), v ∈ sectors B c p q →
      (adjustable c p q M).mkQ ((J x).val.prodMap (J x).val v) ∈ Z) :
    finrank ℂ (invisible B) * finrank ℂ X ≤ finrank ℂ Z := by
  let := Defect.finite B ok size hr irr
  obtain ⟨t⟩ := hasSection B
  obtain ⟨F,hF⟩ := sector_embedding ok size hr irr pq hc t (finBasis ℂ (invisible B))
    lift J inj Z land
  have h := LinearMap.finrank_le_finrank_of_injective hF
  simpa only [finrank_pi_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    smul_eq_mul] using h

theorem sector_bound [FiniteDimensional ℂ W] (lift : CanLift B p q M) :
    finrank ℂ (invisible B) * finrank ℂ L ≤ finrank ℂ (projectedSectors B c p q M) := by
  apply sector_rank ok size hr irr pq hc lift LinearMap.id Function.injective_id
  intro f v hv
  let A := fun g : L => (sectors B c p q).map
    ((adjustable c p q M).mkQ.comp (g.val.prodMap g.val))
  exact (le_iSup A f) (show _ ∈ A f from ⟨v,hv,rfl⟩)

end CatLib.Frobenius.External.Chord.PacketTest
