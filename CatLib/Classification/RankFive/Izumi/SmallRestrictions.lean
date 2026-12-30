/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:44:26 +08:00
-/
module

public import CatLib.Classification.RankFive.Izumi.Induction
public import CatLib.Classification.RankFive.Izumi.Quadratic
public import CatLib.FusionCategory.Center.RestrictionGap

/-! # The gap in dimensions among the vacuum constituents -/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Izumi
open CategoryTheory MonoidalCategory FusionCenter Row
open scoped Classical
attribute [local instance] centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 4096

theorem vacuum_four {v : Row} (a : v 0 = 1)
    (c : v 0 * v 1 ≤ 1) (d : size v = mass / 4) :
    light v = 3 ∧ heavy v = 3 ∧ weight v = 1 := by
  have e := size_coordinates (r := v) (m := 3) (by rw [d,mass]; push_cast; ring)
  rw [a,one_mul] at c
  refine ⟨e.1,e.2,?_⟩
  unfold light at e
  unfold weight
  omega

private theorem five_labels {J : Type*} [Fintype J] (f : J → Row)
    (h : ∑ z, f z 0 * f z 0 = 5) (u v a b c : J) (ab : a ≠ b)
    (hu : f u 0 = 1 ∧ size (f u) = 1)
    (hv : f v 0 = 1 ∧ size (f v) = 1 + 2 * heavyDim)
    (ha : f a 0 = 1 ∧ size (f a) = mass / 4)
    (hb : f b 0 = 1 ∧ size (f b) = mass / 4)
    (hc : f c 0 = 1 ∧ size (f c) = mass / 3)
    (z : J) (ne : z ≠ u) (pos : f z 0 ≠ 0) : 9 < size (f z) := by
  have lt : 1 < 1 + 2 * heavyDim := by linarith [heavyDim_gt]
  have lt' : 1 + 2 * heavyDim < mass / 4 := by unfold mass; linarith [heavyDim_gt]
  have lt'' : mass / 4 < mass / 3 := by unfold mass; linarith [heavyDim_gt]
  have uv : u ≠ v := fun e => by rw [e] at hu; linarith [hu.2,hv.2]
  have ua : u ≠ a := fun e => by rw [e] at hu; linarith [hu.2,ha.2]
  have ub : u ≠ b := fun e => by rw [e] at hu; linarith [hu.2,hb.2]
  have uc : u ≠ c := fun e => by rw [e] at hu; linarith [hu.2,hc.2]
  have va : v ≠ a := fun e => by rw [e] at hv; linarith [hv.2,ha.2]
  have vb : v ≠ b := fun e => by rw [e] at hv; linarith [hv.2,hb.2]
  have vc : v ≠ c := fun e => by rw [e] at hv; linarith [hv.2,hc.2]
  have ac : a ≠ c := fun e => by rw [e] at ha; linarith [ha.2,hc.2]
  have bc : b ≠ c := fun e => by rw [e] at hb; linarith [hb.2,hc.2]
  let s : Finset J := {u,v,a,b,c}
  have base : ∑ j ∈ s, f j 0 * f j 0 = 5 := by
    simp [s,uv,ua,ub,uc,va,vb,vc,ab,ac,bc,hu.1,hv.1,ha.1,hb.1,hc.1]
  have mem : z ∈ s := by
    by_contra n
    have q := Finset.sum_add_sum_compl s (fun i => f i 0 * f i 0)
    rw [h,base] at q
    have bnd := Finset.single_le_sum (f := fun i => f i 0 * f i 0)
      (s := sᶜ) (fun _ _ => Nat.zero_le _) (Finset.mem_compl.mpr n)
    have := Nat.mul_pos (Nat.pos_of_ne_zero pos) (Nat.pos_of_ne_zero pos)
    omega
  simp only [s,Finset.mem_insert,Finset.mem_singleton,ne,false_or] at mem
  rcases mem with h|h|h|h <;> rw [h] <;> linarith [heavyDim_gt,hv.2,ha.2,hb.2,hc.2]

local notation "T" => table Model.izumiEquivariantization
variable {C : Type*} [Category* C] [FusionCategory ℂ C] {e : Fin 5 ≃ SimpleClass C}
    (h : categoryTable ℂ e = T)
    [Fintype (SimpleClass C)] [IsFusionCategory ℂ (Center C)] [Fintype (SimpleClass (Center C))]
local notation "L" => SimpleClass (Center C)
local notation "r" => restriction e

include h in
theorem no_three_dimensional (a b c : L) (ab : a ≠ b)
    (ha : r a 0 = 1 ∧ size (r a) = mass / 4)
    (hb : r b 0 = 1 ∧ size (r b) = mass / 4)
    (hc : r c 0 = 1 ∧ size (r c) = mass / 3)
    (mate : ∀ z : L, 0 < light (r z) → ∃ t : L,
      light (r t) = light (r z) ∧ heavy (r t) + heavy (r z) = 2 * light (r z) ∧
      weight (r t) = weight (r z) ∧ difference (r t) = difference (r z))
    (z : L) (u : r z 0 = 0) (g : r z 1 = 1) (d : r z 2 = 1) : 0 < heavy (r z) := by
  let o : L := fusionUnitClass ℂ
  obtain ⟨x,y,w⟩ := unit_restriction h
  obtain ⟨v,l,m,i,_⟩ := mate o (by change 0 < light (r (fusionUnitClass ℂ)); omega)
  change light (r o) = 1 at x
  change heavy (r o) = 0 at y
  change weight (r o) = 1 at w
  have hv : r v 0 = 1 ∧ size (r v) = 1 + 2 * heavyDim := by
    constructor
    · unfold light at l x; unfold weight at i w; omega
    · rw [size,l,x,show heavy (r v) = 2 by omega]; norm_num
  have ho : r o 0 = 1 ∧ size (r o) = 1 := by
    constructor
    · unfold light at x; unfold weight at w; omega
    · rw [size,x,y]; norm_num
  have vr : ∑ j : L, r j 0 * r j 0 = 5 := by
    simp_rw [vacuum_restriction h]
    rw [Restriction.vacuum_norm, ← Nat.card_congr e,Nat.card_fin]
  by_contra! n
  have dz : fusionFPDim ℂ z.rep = 3 := by
    rw [central_size h,size,light,u,g,d,Nat.eq_zero_of_le_zero n]
    norm_num
  have norm := Restriction.norm_one_of_gap z (fun j ne pos => by
    rw [dz,central_size h]
    have p : r j 0 ≠ 0 := by rwa [vacuum_restriction h]
    rw [show (3 : ℝ)^2 = 9 by norm_num]
    exact five_labels (r) vr o v a b c ab ho hv ha hb hc j ne p)
  rw [← e.sum_comp] at norm
  change ∑ i, r z i * r z i = 1 at norm
  rw [Fin.sum_univ_five,u,g,d] at norm
  omega

end CatLib.RankFive.Izumi
