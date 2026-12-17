/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 23:38:14 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PairFrame

/-! # The possible nonzero operators at the odd rank bound -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Boundary
open Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {α E V : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]

namespace PairFrame

variable {v : α → E} {F : α → α → E →ₗ[ℂ] V} (p : PairFrame v F)

theorem vanish {L : E →ₗ[ℂ] V} (z : L (v p.z) = 0) (b : ∀ i, L (v (p.b i)) = 0) :
    L = 0 := by
  rw [← LinearMap.ker_eq_top]
  apply top_unique
  rw [← p.total]
  apply Submodule.span_le.mpr
  rintro _ (rfl|⟨i,rfl⟩)
  · exact z
  exact b i

def Ends (i : p.I) (x : α) : Prop := x = p.a i ∨ x = p.b i

theorem ends_ne {i : p.I} {x : α} (e : p.Ends i x) : x ≠ p.z :=
  e.elim (fun h => h.symm ▸ p.az i) (fun h => h.symm ▸ p.bz i)

theorem ends_unique {i j : p.I} {x : α} (e : p.Ends i x) (h : p.Ends j x) : i = j := by
  rcases e with e|e <;> rcases h with h|h
  · exact p.ai (e.symm.trans h)
  · exact (p.ab i j (e.symm.trans h)).elim
  · exact (p.ab j i (h.symm.trans e)).elim
  exact p.bi (e.symm.trans h)

theorem partner {x : α} (h : x ≠ p.z) : ∃ i, p.Ends i x := by
  rcases p.cover x with e|⟨i,e⟩|⟨i,e⟩
  · contradiction
  · exact ⟨i,.inl e⟩
  exact ⟨i,.inr e⟩

def Pair (x y : α) : Prop := ∃ i : p.I, p.Ends i x ∧ p.Ends i y

variable (support : ∀ i j k, k ≠ i → k ≠ j → F i j (v k) = 0)
include support

theorem off {x y : α} (hx : x ≠ p.z) (hy : y ≠ p.z) (ne : F x y ≠ 0) :
    p.Pair x y := by
  by_contra h
  apply ne
  have z := support x y p.z hx.symm hy.symm
  apply p.vanish z
  intro i
  by_cases e : p.b i ≠ x ∧ p.b i ≠ y
  · exact support _ _ _ e.1 e.2
  have diff : p.a i ≠ x ∧ p.a i ≠ y := by
    have a := p.ab i i
    have n : ¬ (p.Ends i x ∧ p.Ends i y) := fun t => h ⟨i,t⟩
    unfold Ends at n
    grind
  have h0 := support x y _ diff.1 diff.2
  obtain ⟨c,d,hc,r⟩ := p.rel i
  rw [r,map_add,map_smul,map_smul,z,smul_zero,add_zero] at h0
  exact (smul_eq_zero.mp h0).resolve_left hc

theorem star {x : α} (ne : F p.z x ≠ 0) : F p.z x (v p.z) ≠ 0 := by
  intro z
  apply ne
  apply p.vanish z
  intro i
  by_cases e : p.b i = x
  · subst x
    have h0 := support p.z (p.b i) _ (p.az i) (p.ab i i)
    obtain ⟨c,d,hc,r⟩ := p.rel i
    rw [r,map_add,map_smul,map_smul,z,smul_zero,add_zero] at h0
    exact (smul_eq_zero.mp h0).resolve_left hc
  exact support _ _ _ (p.bz i) e

theorem star_other {i : p.I} {x : α} (e : ¬ p.Ends i x) (ne : F p.z x ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ v (p.a i) = c • v (p.b i) := by
  obtain ⟨c,d,hc,r⟩ := p.rel i
  have a := support p.z x _ (p.az i) (fun h => e (.inl h.symm))
  have b := support p.z x _ (p.bz i) (fun h => e (.inr h.symm))
  rw [r,map_add,map_smul,map_smul,b,smul_zero,zero_add] at a
  have zero := (smul_eq_zero.mp a).resolve_right (p.star support ne)
  exact ⟨c,hc,by rw [r,zero,zero_smul,add_zero]⟩

theorem stars {x y : α} (apart : ¬ p.Pair x y)
    (ny : F p.z y ≠ 0) (i : p.I) : F p.z x (v (p.b i)) = 0 := by
  by_cases e : p.b i = x
  · subst x
    obtain ⟨c,hc,r⟩ := p.star_other support (i := i)
      (fun h => apart ⟨i,.inr rfl,h⟩) ny
    have a := support p.z (p.b i) _ (p.az i) (p.ab i i)
    rw [r,map_smul] at a
    exact (smul_eq_zero.mp a).resolve_left hc
  exact support _ _ _ (p.bz i) e

end PairFrame

/-- Two commuting differences from the identity with a common fixed
hyperplane are proportional if the first comes from a nonidentity
periodic operator. -/
theorem star_multiple (s : Set E) (z : E) (span : Submodule.span ℂ (insert z s) = ⊤)
    (A B : End ℂ E) (a : ∀ x ∈ s, A x = 0) (b : ∀ x ∈ s, B x = 0)
    (comm : Commute A B) (nz : A z ≠ 0) {r : ℕ} (hr : 0 < r)
    (per : (A + 1)^r = 1) : ∃ t : ℂ, B = t • A := by
  have coord (x : E) : ∃ t : ℂ, A x = t • A z ∧ B x = t • B z := by
    obtain ⟨t,y,hy,e⟩ := Submodule.mem_span_insert.mp
      (show x ∈ Submodule.span ℂ (insert z s) by rw [span]; trivial)
    have u : A y = 0 := (show Submodule.span ℂ s ≤ LinearMap.ker A from
      Submodule.span_le.mpr (fun _ hx => a _ hx)) hy
    have v : B y = 0 := (show Submodule.span ℂ s ≤ LinearMap.ker B from
      Submodule.span_le.mpr (fun _ hx => b _ hx)) hy
    exact ⟨t,by rw [e,map_add,map_smul,u,add_zero],by rw [e,map_add,map_smul,v,add_zero]⟩
  obtain ⟨t,h,k⟩ := coord (A z)
  have ne : t ≠ 0 := by
    intro e
    rw [e,zero_smul] at h
    have pow (n : ℕ) : ((A + 1)^n) z = (n : ℂ) • A z + z := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ',End.mul_apply,ih,LinearMap.add_apply,End.one_apply,map_add,map_smul,
          h,smul_zero,zero_add,Nat.cast_succ,add_smul,one_smul]
        abel
    have eq := pow r
    rw [per,End.one_apply] at eq
    exact nz ((smul_eq_zero.mp (add_right_cancel (eq.symm.trans (zero_add z).symm))).resolve_left
      (Nat.cast_ne_zero.mpr hr.ne'))
  obtain ⟨u,h',_⟩ := coord (B z)
  have d : B z = (t⁻¹*u) • A z := by
    rw [mul_smul,← h',← End.mul_apply,comm.eq,End.mul_apply,k,inv_smul_smul₀ ne]
  refine ⟨t⁻¹*u,LinearMap.ext fun x => ?_⟩
  obtain ⟨w,l,m⟩ := coord x
  rw [LinearMap.smul_apply,l,m,d,smul_comm]

end CatLib.Frobenius.Boundary
