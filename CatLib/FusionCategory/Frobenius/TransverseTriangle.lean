/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 00:24:26 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BadCycle

/-! # Commuting operators transverse to a triangle -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.RankOneUpdate.BadCycle
open Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

variable {V : Type} [AddCommGroup V] [Module ℂ V]
local notation "M" => End ℂ V
local notation "tr" => LinearMap.trace ℂ V

private theorem minor {x y z : V} {f k : Dual ℂ V}
    (span : ∀ v : V, ∃ a b c : ℂ, v = a • x + b • y + c • z)
    {P Q : M} (np : P ≠ 0) (nq : Q ≠ 0) (pq : Commute P Q)
    (px : P x = 0) (pz : P z = 0) (qy : Q y = 0) (qz : Q z = 0)
    (fp : ∀ v, f (P v) = 0) (kp : ∀ v, k (P v) = 0) :
    f y * k z = f z * k y := by
  have py : P y ≠ 0 := by
    intro e
    apply np
    ext v
    obtain ⟨a,b,c,rfl⟩ := span v
    simp [px,e,pz]
  have qx : Q x ≠ 0 := by
    intro e
    apply nq
    ext v
    obtain ⟨a,b,c,rfl⟩ := span v
    simp [e,qy,qz]
  obtain ⟨a,b,c,e⟩ := span (P y)
  have zero : Q (P y) = 0 := by rw [← End.mul_apply,← pq.eq,End.mul_apply,qy,map_zero]
  rw [e,map_add,map_add,map_smul,map_smul,map_smul,qy,qz,smul_zero,smul_zero,add_zero,add_zero] at zero
  have a0 := (smul_eq_zero.mp zero).resolve_right qx
  rw [a0,zero_smul,zero_add] at e
  have u := fp y
  have w := kp y
  rw [e,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at u w
  by_cases hb : b = 0
  · have hc : c ≠ 0 := by intro h; rw [hb,h,zero_smul,zero_smul,add_zero] at e; exact py e
    rw [hb,zero_mul,zero_add] at u w
    rw [(mul_eq_zero.mp u).resolve_left hc,(mul_eq_zero.mp w).resolve_left hc,zero_mul,mul_zero]
  apply mul_left_cancel₀ hb
  linear_combination k z * u - f z * w

private theorem kill_vector {P : M} {f : Dual ℂ V} {x : V} (e : P * f.smulRight x = 0)
    (ne : f.smulRight x ≠ 0) : P x = 0 := by
  by_contra bad
  apply ne
  ext v
  have z : f v • P x = 0 := by rw [← map_smul]; exact LinearMap.congr_fun e v
  rw [LinearMap.smulRight_apply,(smul_eq_zero.mp z).resolve_right bad,zero_smul,LinearMap.zero_apply]

private theorem kill_form {P : M} {f : Dual ℂ V} {x : V} (e : f.smulRight x * P = 0)
    (ne : f.smulRight x ≠ 0) (v : V) : f (P v) = 0 := by
  have z : f (P v) • x = 0 := LinearMap.congr_fun e v
  exact (smul_eq_zero.mp z).resolve_right fun t => ne (by rw [t]; simp)

variable [FiniteDimensional ℂ V] {S : Set (End ℂ V)} {A B C : End ℂ V} (h : BadCycle S A B C)
include h

theorem transverse {P Q : M} (rp : RankOneOrZero P) (rq : RankOneOrZero Q)
    (pa : Commute P A) (pc : Commute P C) (qb : Commute Q B) (qc : Commute Q C)
    (pq : Commute P Q) : P = 0 ∨ Q = 0 := by
  by_contra! bad
  obtain ⟨ap,cp⟩ := h.kill rp pa pc
  obtain ⟨cq,bq⟩ := h.rot.rot.kill rq qc qb
  have na : A ≠ 0 := by intro e; exact h.noncommute (by rw [e]; exact Commute.zero_left _)
  have nb : B ≠ 0 := by intro e; exact h.noncommute (by rw [e]; exact Commute.zero_right _)
  have nc : C ≠ 0 := by intro e; exact h.rot.noncommute (by rw [e]; exact Commute.zero_right _)
  obtain ⟨x,f,rfl⟩ := h.rank _ h.a
  obtain ⟨y,g,rfl⟩ := h.rank _ h.b
  obtain ⟨z,k,rfl⟩ := h.rank _ h.c
  let U := LinearMap.range (f.smulRight x) ⊔ LinearMap.range (g.smulRight y) ⊔
    LinearMap.range (k.smulRight z)
  have total : U = ⊤ := h.total _
    (fun v => Submodule.mem_sup_left (Submodule.mem_sup_left (LinearMap.mem_range_self _ v)))
    (fun v => Submodule.mem_sup_left (Submodule.mem_sup_right (LinearMap.mem_range_self _ v)))
    (fun v => Submodule.mem_sup_right (LinearMap.mem_range_self _ v))
  have span (v : V) : ∃ a b c : ℂ, v = a • x + b • y + c • z := by
    have t : v ∈ U := by rw [total]; trivial
    obtain ⟨u,hu,_,⟨c,rfl⟩,rfl⟩ := Submodule.mem_sup.mp t
    obtain ⟨_,⟨a,rfl⟩,_,⟨b,rfl⟩,rfl⟩ := Submodule.mem_sup.mp hu
    exact ⟨f a,g b,k c,rfl⟩
  have px := kill_vector ap na
  have pz := kill_vector cp nc
  have qy := kill_vector bq nb
  have qz := kill_vector cq nc
  have u := minor span bad.1 bad.2 pq px pz qy qz (kill_form (pa.eq.symm.trans ap) na)
    (kill_form (pc.eq.symm.trans cp) nc)
  have w := minor (x := y) (y := x) (z := z) (fun v => by
    obtain ⟨a,b,c,e⟩ := span v
    exact ⟨b,a,c,by rw [e,add_comm (a • x)]⟩)
    bad.2 bad.1 pq.symm qy qz px pz (kill_form (qb.eq.symm.trans bq) nb)
    (kill_form (qc.eq.symm.trans cq) nc)
  apply h.reversed
  simp only [product_form,LinearMap.trace_smulRight,LinearMap.comp_apply,
    LinearMap.smulRight_apply,map_smul,smul_eq_mul]
  linear_combination g x * u - f y * w

end CatLib.Frobenius.RankOneUpdate.BadCycle
