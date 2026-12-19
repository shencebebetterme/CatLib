/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:21:21 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketSharedPatching

/-! # The overlap of the exchanged displacement with both omission errors -/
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


/-- On the product fixed space one endpoint error determines the other. -/
def endpointGraph (l q : S) : B →ₗ[ℂ] (B × B) := LinearMap.id.prod (-B.ρ (T q l))

def omissionPairs (l p q c : S) :=
  (refined B p q c l).prod (refined B q p l c)

def overlapValues (l p q c : S) :=
  sharedValues B l p q c ⊓ (omissionPairs B l p q c).comap (endpointGraph B l q)

theorem overlap_iff {v : B} :
    v ∈ overlapValues B l p q c ↔ v ∈ sharedValues B l p q c ∧
      v ∈ refined B p q c l ∧ -(B.ρ (T q l) v) ∈ refined B q p l c := Iff.rfl

/-- The endpoint map on tail fixed vectors. -/
def endpoints (l p q c : S) :=
  ((changeMap B p c).prod (changeMap B q l)).comp (fixed B p q).subtype

theorem omissions_in_range (l p q c : S) :
    omissionPairs B l p q c ≤ LinearMap.range (endpoints B l p q c) := by
  rintro ⟨v,w⟩ h
  obtain ⟨a,⟨ha,qa⟩,rfl⟩ := h.1.2
  obtain ⟨d,⟨hd,pd⟩,rfl⟩ := h.2.2
  have hd' : d ∈ fixed B p q := fun i j ip jp iq jq => hd i j iq jq ip jp
  refine ⟨⟨a+d,Submodule.add_mem _ ha hd'⟩,?_⟩
  change (changeMap B p c (a+d),changeMap B q l (a+d)) = _
  rw [map_add,map_add,show changeMap B p c d = 0 from pd,
    show changeMap B q l a = 0 from qa,add_zero,zero_add]

theorem graph_in_range (l p q c : S) :
    (sharedValues B l p q c).map (endpointGraph B l q) ≤
      LinearMap.range (endpoints B l p q c) := by
  rintro _ ⟨u,h,rfl⟩
  obtain ⟨v,hv,rfl⟩ := h.1.1
  have back : B.ρ (T l q * T p c) v = v := sub_eq_zero.mp hv.2
  rw [map_mul,End.mul_apply,both_swap n r l q] at back
  refine ⟨⟨v,hv.1⟩,Prod.ext rfl ?_⟩
  change B.ρ (T q l) v - v = -(B.ρ (T q l) (B.ρ (T p c) v - v))
  rw [map_sub,back,neg_sub]

variable [FiniteDimensional ℂ B]

theorem endpoints_rank (l p q c : S) :
    finrank ℂ (LinearMap.range (endpoints B l p q c)) + finrank ℂ (jointFixed B l p q c) =
      finrank ℂ (fixed B p q) := by
  let F := endpoints B l p q c
  have ker : (LinearMap.ker F).map (fixed B p q).subtype = jointFixed B l p q c := by
    ext v
    constructor
    · rintro ⟨x,h,rfl⟩
      have e : (changeMap B p c x.val,changeMap B q l x.val) = 0 := h
      exact ⟨⟨x.property,congrArg Prod.fst e⟩,congrArg Prod.snd e⟩
    intro h
    exact ⟨⟨v,h.1.1⟩,Prod.ext h.1.2 h.2,rfl⟩
  rw [← ker,Submodule.finrank_map_subtype_eq]
  exact F.finrank_range_add_finrank_ker

theorem overlap_count (l p q c : S) :
    finrank ℂ (refined B p q c l) + finrank ℂ (refined B q p l c) +
      finrank ℂ (jointFixed B l p q c) + finrank ℂ (sharedValues B l p q c) ≤
    finrank ℂ (fixed B p q) + finrank ℂ (overlapValues B l p q c) := by
  let U := sharedValues B l p q c
  let G := endpointGraph B l q
  let V := omissionPairs B l p q c
  let A := refined B p q c l
  let C := refined B q p l c
  let pair := A.subtype.prodMap C.subtype
  have into (a : ↥A × ↥C) : pair a ∈ V := ⟨a.1.property,a.2.property⟩
  have inj : Function.Injective (pair.codRestrict _ into) := by
    intro x y h
    have e : (x.1.val,x.2.val) = (y.1.val,y.2.val) := congrArg Subtype.val h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) (Subtype.ext (congrArg Prod.snd e))
  have rect := LinearMap.finrank_le_finrank_of_injective inj
  rw [finrank_prod] at rect
  have lower : finrank ℂ U ≤ finrank ℂ (U.map G) := by
    let F := G.comp U.subtype
    have mem (u : U) : F u ∈ U.map G := ⟨u.val,u.property,rfl⟩
    apply LinearMap.finrank_le_finrank_of_injective (f := F.codRestrict _ mem)
    intro x y e
    exact Subtype.ext (congrArg Prod.fst (congrArg Subtype.val e))
  have upper : finrank ℂ ↥(V ⊓ U.map G) ≤ finrank ℂ (overlapValues B l p q c) := by
    have inc : V ⊓ U.map G ≤ (overlapValues B l p q c).map G := by
      rintro _ ⟨h,⟨v,hv,rfl⟩⟩
      exact ⟨v,⟨hv,h⟩,rfl⟩
    exact (Submodule.finrank_mono inc).trans (Submodule.finrank_map_le _ _)
  have sum := Submodule.finrank_sup_add_finrank_inf_eq V (U.map G)
  have bound := Submodule.finrank_mono (sup_le (omissions_in_range B l p q c)
    (graph_in_range B l p q c))
  have dim := endpoints_rank B l p q c
  change finrank ℂ A + finrank ℂ C + _ + finrank ℂ U ≤ _
  change finrank ℂ ↥(V ⊔ U.map G) ≤ _ at bound
  omega

end CatLib.Frobenius.External.Chord.PacketTest
