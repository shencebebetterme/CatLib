/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 04:05:42 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PentagonDiagram
public import CatLib.FusionCategory.Frobenius.HexagonRelations
public import CatLib.FusionCategory.Frobenius.ShiftedTraces

/-! # Reversing a trace across a pentagon

On a rank-one map every commuting automorphism acts by a nonzero scalar.
Use this twice in the rotated five-endpoint relation, first outside the
trace and then on the commutator inside it.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open Module External
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

theorem Pentagon.Diagram.reorder {G : Type} [Group G] (p : Diagram G) :
    (p.a⁻¹*p.d)*(p.c*p.e⁻¹)*p.b = p.b*(p.c*p.e⁻¹)*(p.a⁻¹*p.d) := by
  have eq := mul_right_cancel (show
      (p.d*p.b⁻¹*p.a⁻¹*(p.c*p.e⁻¹))*p.a⁻¹ = (p.c*p.e⁻¹*p.a⁻¹*(p.d*p.b⁻¹))*p.a⁻¹ from by
    simpa only [mul_assoc] using p.rel.eq)
  rw [p.bd.symm.inv_right.eq,mul_assoc p.b⁻¹,p.da.inv_right.eq,
    ← p.bd.symm.inv_right.eq] at eq
  have w := congrArg (fun x => p.b*x*p.b) eq
  simpa only [mul_assoc,mul_inv_cancel_left,inv_mul_cancel,mul_one] using w

namespace RankOneUpdate

variable {V : Type} [AddCommGroup V] [Module ℂ V]
local notation "M" => End ℂ V
local notation "tr" => LinearMap.trace ℂ V

theorem commute_scale {A : M} (r : RankOneOrZero A) {x : Mˣ} (h : Commute A x.val) :
    ∃ c : ℂ, c ≠ 0 ∧ A*x.val = c • A := by
  by_cases zero : A = 0
  · exact ⟨1,one_ne_zero,by simp [zero]⟩
  obtain ⟨u,f,rfl⟩ := r
  obtain ⟨y,hy⟩ := DFunLike.ne_iff.mp zero
  change f y • u ≠ (0 : V) at hy
  have ny : f y ≠ 0 := fun e => hy (by rw [e,zero_smul])
  have e := LinearMap.congr_fun h.eq y
  simp only [End.mul_apply,LinearMap.smulRight_apply,map_smul] at e
  have eq : f.smulRight u * x.val = ((f y)⁻¹ * f (x.val y)) • f.smulRight u := by
    rw [h.eq]
    ext z
    simp only [End.mul_apply,LinearMap.smulRight_apply,map_smul,LinearMap.smul_apply]
    rw [smul_comm _ (f z),mul_smul,e,inv_smul_smul₀ ny]
  refine ⟨_,?_,eq⟩
  intro hz
  apply zero
  have a := congrArg (fun w => w * (x⁻¹).val) eq
  simpa only [hz,zero_smul,zero_mul,mul_assoc,← Units.val_mul,mul_inv_cancel,Units.val_one,
    mul_one] using a

theorem trace_reorder {A B C X Z : M} {u v t : ℂ} (hu : u ≠ 0) (hv : v ≠ 0)
    (l : C*X = u • C) (r : X*C = u • C) (az : A*Z = v • A)
    (bz : Commute B Z) (za : Commute Z A)
    (rel : X*(B*Z)*(A + t • 1) = (A + t • 1)*(B*Z)*X) :
    tr (C*(A*B)) = tr (C*(B*A)) := by
  have e := congrArg (fun w => tr (C*w)) rel
  rw [← mul_assoc,← mul_assoc,l,smul_mul_assoc,smul_mul_assoc,
    ← mul_assoc C ((A + t • 1)*(B*Z)),LinearMap.trace_mul_comm,← mul_assoc X,r,
    smul_mul_assoc,map_smul,map_smul] at e
  have f := smul_right_injective ℂ hu e
  rw [mul_add,mul_smul_comm,mul_one,add_mul,smul_mul_assoc,one_mul,mul_add,mul_smul_comm,
    map_add,map_add,add_left_inj,mul_assoc C,mul_assoc B,za.eq,az,bz.eq,← mul_assoc A,az,mul_smul_comm,smul_mul_assoc,
    mul_smul_comm,mul_smul_comm,map_smul,map_smul] at f
  exact (smul_right_injective ℂ hv f).symm

def Flip (A B C : M) : Prop := tr (A*(B*C)) = tr (A*(C*B))

variable {A B C : End ℂ V} {a b c : (End ℂ V)ˣ}

theorem Flip.rot (h : Flip A B C) : Flip B C A := by
  unfold Flip at *
  rw [← mul_assoc B C,LinearMap.trace_mul_comm,LinearMap.trace_mul_comm _ B,mul_assoc]
  exact h

theorem Flip.swap (h : Flip A B C) : Flip B A C := Eq.symm h.rot

theorem Flip.comm (h : Commute A B) : Flip A B C := by
  unfold Flip
  rw [← mul_assoc,h.eq,mul_assoc,LinearMap.trace_mul_comm,mul_assoc]

structure Lift (a : Mˣ) (A : M) : Prop where
  rank : RankOneOrZero A
  shift : ∃ t : ℂ, a.val = A + t • 1

theorem Lift.comm (ha : Lift a A) (h : Commute a b) : Commute A b.val := by
  obtain ⟨t,e⟩ := ha.shift
  have f : Commute a.val b.val := congrArg Units.val h.eq
  rw [e] at f
  simpa only [add_sub_cancel_right] using f.sub_left ((Commute.one_left _).smul_left t)

theorem Lift.both (ha : Lift a A) (hb : Lift b B) (h : Commute a b) : Commute A B := by
  obtain ⟨t,e⟩ := hb.shift
  have f := ha.comm h
  rw [e] at f
  simpa only [add_sub_cancel_right] using f.sub_right ((Commute.one_right _).smul_right t)

theorem flip_pentagon {x y z : Mˣ}
    (ha : Lift a A) (hb : Lift b B) (hc : Lift c C)
    (p : Hexagon.Five y z x a b)
    (xb : Commute x b) (ay : Commute a y) (xc : Commute x c) (yc : Commute y c) :
    Flip A B C := by
  let d : Pentagon.Diagram Mˣ := ⟨y,z,x,a,b,p.ac,p.db.symm,xb,ay,p.be.symm,
    Pentagon.Diagram.relation p.db.symm xb ay p.rel⟩
  have rel : (x⁻¹*y)*(b*z⁻¹)*a = a*(b*z⁻¹)*(x⁻¹*y) := d.rot.rot.reorder
  have comm := hc.comm (xc.symm.inv_right.mul_right yc.symm)
  have comm' := ha.comm p.db.inv_right
  obtain ⟨u,hu,eq⟩ := commute_scale hc.rank comm
  obtain ⟨v,hv,eq'⟩ := commute_scale ha.rank comm'
  obtain ⟨t,e⟩ := ha.shift
  have r := congrArg Units.val rel
  simp only [Units.val_mul,e] at r
  have h : Flip C A b.val := trace_reorder hu hv eq (comm.symm.eq.trans eq) eq'
    (show Commute b.val (z⁻¹).val from congrArg Units.val p.be.symm.inv_right.eq)
    comm'.symm r
  obtain ⟨s,f⟩ := hb.shift
  unfold Flip at h
  rw [f,mul_add,mul_smul_comm,mul_one,add_mul,smul_mul_assoc,one_mul,
    mul_add,mul_add C _ (s • A),map_add,map_add,add_left_inj] at h
  exact (show Flip C A B from h).rot

variable [FiniteDimensional ℂ V]

theorem Flip.integral {S : Set (End ℂ V)} (h : Flip A B C)
    (rank : ∀ T ∈ S, RankOneOrZero T) (two : Tests S 2)
    (ha : A ∈ S) (hb : B ∈ S) (hc : C ∈ S) : IsIntegral ℤ (tr (A*(B*C))) := by
  unfold Flip at h
  have pair (X Y : M) (hx : X ∈ S) (hy : Y ∈ S) : IsIntegral ℤ (tr (X*Y)) := by
    simpa using two [X,Y] (by simp [hx,hy]) (by simp)
  have prod : tr (A * (B * C)) * tr (A * (C * B)) =
      tr (A*B) * tr (B*C) * tr (C*A) := by
    obtain ⟨x,f,rfl⟩ := rank _ ha
    obtain ⟨y,g,rfl⟩ := rank _ hb
    obtain ⟨z,k,rfl⟩ := rank _ hc
    simp only [product_form,LinearMap.trace_smulRight,LinearMap.comp_apply,
      LinearMap.smulRight_apply,map_smul,smul_eq_mul]
    ring
  apply IsIntegral.of_pow (show 0 < 2 by decide)
  rw [← h] at prod
  rw [sq]
  exact prod.symm ▸ ((pair A B ha hb).mul (pair B C hb hc)).mul (pair C A hc ha)

end RankOneUpdate
end CatLib.Frobenius
