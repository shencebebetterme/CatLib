/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 07:18:14 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.NeighborProducts
public import CatLib.FusionCategory.Frobenius.ThinWindow

/-! # Two crossing short twists cannot both have rank one

The five-point identity gives an additive increment after projection
by the second twist difference. Iterating around the period of the
first twist forces this increment to vanish. This avoids any rank
assumption on the longer diagonals of the pentagon.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

section
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) {a b c d e : G} {r : ℕ}

theorem CyclicFive.projected (p : CyclicFive a b c d e) (hr : 0 < r) (per : a^r = 1)
    (ac : (ρ a - 1) * (ρ c - 1) = 0) (bd : (ρ b - 1) * (ρ d - 1) = 0)
    (u : V) (hu : ρ a u = ρ d (ρ c u)) : (ρ b - 1) ((ρ c - 1) u) = 0 := by
  let L := ρ b - 1
  let z := (ρ c - 1) u
  have fixed : ρ a z = z := sub_eq_zero.mp (kill_apply ac u)
  have hz (k : ℕ) : ρ (a^k) z = z := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ,map_mul,End.mul_apply,fixed,ih]
  have ind (k : ℕ) : L (ρ (a^k) u) = L u + k • L z := by
    induction k with
    | zero => simp
    | succ k ih =>
      have da := (p.2.2.2.1.symm.pow_left k).map ρ
      have cu : ρ c u = u + z := by unfold z; rw [LinearMap.sub_apply,End.one_apply,add_comm,sub_add_cancel]
      rw [pow_succ,map_mul,End.mul_apply,hu,← End.mul_apply (ρ (a^k)),da.eq,End.mul_apply,
        show ∀ v, L (ρ d v) = L v from kill_fixed ρ bd,cu,map_add,hz,map_add,ih,
        succ_nsmul,add_assoc]
  have t := ind r
  rw [per,map_one,End.one_apply,eq_comm,add_eq_left] at t
  rw [← Nat.cast_smul_eq_nsmul ℂ] at t
  exact (smul_eq_zero.mp t).resolve_left (by exact_mod_cast hr.ne')

theorem CyclicFive.projected_product (p : CyclicFive a b c d e) (hr : 0 < r) (per : a^r = 1)
    (ac : (ρ a - 1) * (ρ c - 1) = 0) (bd : (ρ b - 1) * (ρ d - 1) = 0)
    (be : (ρ b - 1) * (ρ e - 1) = 0) (ce : (ρ c - 1) * (ρ e - 1) = 0)
    {v : V} (va : (ρ a - 1) v = 0) (vc : (ρ c - 1) v = 0) (vd : (ρ d - 1) v = 0) :
    (ρ b - 1) ((ρ c - 1) ((ρ b - 1) v)) = 0 := by
  have inv (x : G) (z : (ρ x - 1) v = 0) : ρ x⁻¹ v = v := by
    have f := congrArg (ρ x⁻¹) (show ρ x v = v from sub_eq_zero.mp z)
    rwa [← End.mul_apply,← map_mul,inv_mul_cancel,map_one,End.one_apply,eq_comm] at f
  have f := LinearMap.congr_fun (congrArg ρ p.push) v
  simp only [map_mul ρ,End.mul_apply,inv a va,inv c vc,inv d vd] at f
  have h := projected ρ p hr per ac bd _ f
  have eq : ρ b (ρ e⁻¹ v) = (ρ b - 1) v + ρ e⁻¹ v := by
    rw [← kill_inv ρ be v,LinearMap.sub_apply,End.one_apply,sub_add_cancel]
  rwa [eq,map_add (ρ c - 1),kill_inv ρ ce,vc,add_zero] at h

end

variable {n r : ℕ} {S : Finset ℕ}
    {B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)} [FiniteDimensional ℂ B]
    {β : cocycles₁ B} {x : S → B}
local notation "T" => bothEnds (S := S) n r
local notation "F" => delta (homogeneous β)
local notation "v" => (fun i => (x i,(1 : ℂ)))

theorem WindowWitness.thin_turn (w : WindowWitness B β x)
    {a b c d e : S} (bc : CyclicGap b c) (cd : CyclicGap c d) (de : CyclicGap d e)
    (ha : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e)
    (p : CyclicFive (T a c) (T b d) (T c e) (T a d) (T b e))
    (ub : F b d (v b) ≠ 0) (ud : F b d (v d) ≠ 0)
    (zc : F c e (v c) ≠ 0) (ze : F c e (v e) ≠ 0)
    (u : Thin (F b d)) (z : Thin (F c e)) : False := by
  have h := bc.ne
  have j := cd.ne
  have k := de.ne
  have be' := CyclicGap.three w.size bc cd de
  have ce' := CyclicGap.two w.size cd de
  have bd' := CyclicGap.two w.size bc cd
  have rev (i j k l : S) (s : Separated i j k l) : Separated k l i j := by
    unfold Separated at *
    grind
  have ca := w.kills z ze ha.2.2.2.symm ce'.symm (rev a c c e (cd.sep de ha.2.2.1 j))
  have be := w.kills u ud bd'.symm k (rev b e b d (bc.sep cd h ce'.symm))
  have ce := w.kills z zc h.symm ce' (rev b e c e (cd.sep de bd' k.symm))
  have bd := w.kills u ub ha.1.symm bd' (rev a d b d (bc.sep cd ha.2.1 j.symm))
  have h := CyclicFive.projected_product (homogeneous β) p w.level (both_period w.ok _ _)
    ca.2 bd.1 be.1 ce.1 (w.support a c b (by grind) (by grind))
      (w.support c e b (by grind) (by grind)) (w.support a d b (by grind) (by grind))
  have pair := w.moves_next bc cd de ub ze
  exact pair.1 (kernel_kill _ (z.kill (show F c e (F b d (v b)) ≠ 0 from
    fun t => pair.2 (kernel_kill _ (u.kill ub t))) h))

theorem WindowWitness.thin_neighbors (w : WindowWitness B β x)
    {b c d e : S} (bc : Gap b c) (cd : Gap c d) (de : Gap d e)
    (u : Thin (F b d)) (z : Thin (F c e)) : False := by
  obtain ⟨a,_,ha⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({b,c,d,e} : Finset S).card < Finset.univ.card by
      rw [Finset.card_univ,Fintype.card_coe]
      have := Finset.card_insert_le b ({c,d,e} : Finset S)
      have : ({c,d,e} : Finset S).card ≤ 3 := Finset.card_le_three
      have := w.size
      omega)
  simp at ha
  have b₁ := bc.lt
  have c₁ := cd.lt
  have d₁ := de.lt
  have ub := (w.short bc cd).1
  have ud := (w.short bc cd).2
  have zc := (w.short cd de).1
  have ze := (w.short cd de).2
  have p : CyclicFive (T a c) (T b d) (T c e) (T a d) (T b e) :=
    by
      have := bc.out a
      have := cd.out a
      have := de.out a
      apply circle_five w.ok
      grind
  exact w.thin_turn (.inl bc) (.inl cd) (.inl de) ha p ub ud zc ze u z

def LargeNeighbors {V : Type} [AddCommGroup V] [Module ℂ V]
    (τ : Representation ℂ (orderedMoving (n := n) r 1 S) V) : Prop :=
  ∀ a b c d : S, Gap a b → Gap b c → Gap c d →
    ¬ (Thin (τ (T a c) - 1) ∧ Thin (τ (T b d) - 1))

theorem WindowWitness.large_neighbors (w : WindowWitness B β x) : LargeNeighbors B.ρ := by
  rintro a b c d ab bc cd ⟨h,k⟩
  exact w.thin_neighbors ab bc cd (w.rank h ab.lt.ne.symm bc.lt.ne)
    (w.rank k bc.lt.ne.symm cd.lt.ne)

theorem joint_of_thin_neighbors (hr : 0 < r) (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
    (ss : B.ρ.IsSemisimpleRepresentation)
    {a b c d : S} (ab : Gap a b) (bc : Gap b c) (cd : Gap c d)
    (h : Thin (B.ρ (T a c) - 1)) (k : Thin (B.ρ (T b d) - 1)) :
    JointOn (fun f : OrderedFace n S => (f.cut r).subtype) B := by
  apply joint_of_simple_subrepresentations _ B ss
  intro C _ irr i inj eq γ hγ
  by_contra bad
  choose y hy using omitted C γ ok size hγ
  have w : WindowWitness C γ y := ⟨hr,ok,size,irr,hγ,bad,hy⟩
  exact w.large_neighbors a b c d ab bc cd ⟨h.restrict i inj eq,k.restrict i inj eq⟩

end CatLib.Frobenius.External.Chord
