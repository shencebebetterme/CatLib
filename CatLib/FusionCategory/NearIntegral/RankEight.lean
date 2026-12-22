/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 05:02:55 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Eight.Equal

/-! # Commutativity of near-integral categories through rank eight -/

@[expose] public section
noncomputable section
namespace CatLib.IsNearIntegralAt
open CategoryTheory Limits MonoidalCategory FusionCenter FusionCenter.Restriction
open GrothendieckRing Finset
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid fusionCategory_center
set_option synthInstance.maxHeartbeats 18000
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 180
open InducedUnit CharacterProjector SelfDualSphericalization
set_option backward.isDefEq.respectTransparency true
variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {ρ : SimpleClass C} (h : IsNearIntegralAt ℂ ρ)
local notation "I" => SimpleClass C
local notation "L" => SimpleClass (Center C)
local notation "κ" => fusionMultiplicity ℂ ρ.rep ρ.rep ρ.rep
local notation "n" => (fun i : I => (fusionMultiplicity ℂ (SimpleClass.rep i) ρ.rep ρ.rep : ℤ))
local notation "N" => (∑ i ∈ univ.erase ρ, n i ^ 2 : ℤ)
variable (p : PivotalStructure C)
local notation "x" => pivotalDimension ℂ p ρ.rep

attribute [local instance] FusionCategory.center BraidedFusionCategory.ofExisting
variable [Fintype (SimpleClass (Center C))]

set_option quotPrecheck false
local notation "G" => (∑ i : I, pivotalDimension ℂ p i.rep ^ 2)

local notation "U" => centralInductionObj ℂ (𝟙_ C)

local notation "K" => GrothendieckRing C
local notation "V" => averageUnit (C:=C)
local notation "S" => inducedUnitSupport (C:=C)

namespace Eight
local notation "D" => fun j : SimpleClass (Center C) => pivotalDimension ℂ p (SimpleClass.rep j).1

local notation "u" => fusionUnitClass (C:=C) ℂ
local notation "T" => univ.erase ρ
local notation "R" => (univ.erase ρ).erase (fusionUnitClass (C:=C) ℂ)
variable {p}


open Pattern

include h in
theorem distinct (hs : p.IsSpherical) (P : Pattern (ρ:=ρ) p)
    (bc : P.c ≤ P.b) (ne : P.b ≠ P.c) (A : Sorted (ρ:=ρ)) : False := by
  let : Nonempty (I) := ⟨ρ⟩
  obtain ⟨W⟩ := Data.exists_of_ne hs ne
  have e := W.candidate h A hs bc ne
  have dims : A.labels.map (n) = [1,1,2,2,3,4] := by
    have m := congrArg (fun a : Sizes × List Entry => a.2.map Entry.d) e
    change (A.labels.map W.entry).map Entry.d = _ at m
    rw [List.map_map] at m
    exact m
  have c3 : ((T).filter (fun i => n i = 3)).card = 1 := by
    have z := count h A 3
    rw [dims] at z
    exact_mod_cast (z.trans (by decide : _ = (1:ℤ)))
  have c4 : ((T).filter (fun i => n i = 4)).card = 1 := by
    have z := count h A 4
    rw [dims] at z
    exact_mod_cast (z.trans (by decide : _ = (1:ℤ)))
  obtain ⟨a,ma,da,fa⟩ := fixed h _ c3
  obtain ⟨b,mb,db,fb⟩ := fixed h _ c4
  obtain ⟨g,hg,w⟩ := List.mem_map.mp (show (⟨1,1,1⟩ : Entry) ∈ A.labels.map W.entry by
    rw [show A.labels.map W.entry = last.2 from congrArg Prod.snd e]
    simp [last])
  have mg := (A.perm.mem_iff.trans mem_toList).mp hg
  have dg : n g = 1 := congrArg Entry.d w
  have v := W.trace hs g mg
  rw [w,show P.sizes = last.1 from congrArg Prod.fst e,
    show P.t = 12 from congrArg (fun a : Sizes × List Entry => a.1.t) e] at v
  norm_num [last,Entry.res,Entry.lin] at v
  have ab : a ≠ b := by rintro rfl; omega
  have ar := (mem_erase.mp ma).1
  have br := (mem_erase.mp mb).1
  have f := (fa _ (mem_erase.mp mg).2 dg).1
  have g' := (fb _ (mem_erase.mp mg).2 dg).1
  let F := fun i : I => (simpleBasis ℂ).repr (of g.rep * of i.rep) i
  have nn (i) : 0 ≤ F i := by
    unfold F
    rw [← of_tensor,repr_of]
    exact Int.natCast_nonneg _
  have low := sum_le_sum_of_subset_of_nonneg (f:=F) (subset_univ ({a,b,ρ} : Finset I))
    (fun i _ _ => nn i)
  have y : F a = 1 := by
    unfold F
    rw [f,← simpleBasis_apply ℂ,Module.Basis.repr_self,Finsupp.single_eq_same]
  have z : F b = 1 := by
    unfold F
    rw [g',← simpleBasis_apply ℂ,Module.Basis.repr_self,Finsupp.single_eq_same]
  have t : F ρ = 1 := by
    unfold F
    rw [← of_tensor,repr_of]
    exact dg
  rw [sum_insert (by simp [ab,ar]),sum_insert (by simp [br]),sum_singleton,y,z,t] at low
  rw [averageUnit_coefficient] at v
  unfold F at low
  omega

include h in
theorem ordered (hs : p.IsSpherical) (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ)
    (P : Pattern (ρ:=ρ) p) (bc : P.c ≤ P.b) (A : Sorted (ρ:=ρ)) : IsMulCommutative (K) := by
  by_cases e : P.b = P.c
  · have q : A.labels.map (n) ∈ equalCases :=
      List.mem_filterMap.mpr ⟨_,A.possibilities_mem h P hs bc,ite_eq_left e⟩
    rw [equal_cases] at q
    exact equal_dimensions h A irr (by simpa only [List.mem_cons,List.not_mem_nil,or_false,or_self] using q)
  exact (distinct h hs P bc e A).elim

end Eight

include h in
/-- Proposition 4.4 up to rank eight. The proof uses no classification of
fusion rings or categories of the seven-label complement. -/
theorem commutative_of_rank_le_eight (irr : ¬ IsWeaklyIntegralFusion (C:=C) ℂ)
    (small : Nat.card (I) ≤ 8) : IsMulCommutative (K) := by
  rcases small.eq_or_lt with rank|lo
  · obtain ⟨p,hs⟩ := h.spherical_and_pseudoUnitary_conjugate.1
    by_contra bad
    obtain ⟨P⟩ := Eight.pattern h p hs irr rank bad
    obtain ⟨A⟩ := Eight.sorted rank (Eight.Pattern.unit_data h).1
    rcases le_total P.c P.b with bc|cb
    · exact bad (Eight.ordered h hs irr P bc A)
    · exact bad (Eight.ordered h hs irr P.swap cb A)
  exact h.commutative_of_rank_le_seven irr (by omega)

end CatLib.IsNearIntegralAt
