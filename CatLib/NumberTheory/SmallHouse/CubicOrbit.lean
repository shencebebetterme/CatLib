/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 04:37:27 +08:00
-/
module

public import CatLib.NumberTheory.SmallHouse.Maximum

/-! # Signed cyclic orbits of three conjugate squares -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean.Cubic
open Finset Filter Topology Polynomial
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open scoped ComplexConjugate
variable {n : ℕ} {x : ℂ}

private theorem cycle (pos : 0 < n) (hx : x ∈ R n) (deg : (minpoly ℤ x).natDegree = 3) :
    ∃ τ : Aut, τ (τ (τ x)) = x ∧ x ≠ τ x ∧ τ x ≠ τ (τ x) ∧ τ (τ x) ≠ x ∧
      ∀ σ : Aut, σ x = x ∨ σ x = τ x ∨ σ x = τ (τ x) := by
  have i := integral pos hx
  have h : x ∈ orbit x := (mem_orbit i).mpr ⟨AlgEquiv.refl,rfl⟩
  obtain ⟨y,z,ne,e⟩ := card_eq_two.mp (show ((orbit x).erase x).card = 2 by
    rw [card_erase_of_mem h,orbit_degree i,deg])
  have m : y ∈ (orbit x).erase x := by simp [e]
  have p : z ∈ (orbit x).erase x := by simp [e]
  obtain ⟨yx,ym⟩ := mem_erase.mp m
  obtain ⟨zx,zm⟩ := mem_erase.mp p
  obtain ⟨τ,rfl⟩ := (mem_orbit i).mp ym
  obtain ⟨ρ,rfl⟩ := (mem_orbit i).mp zm
  have all (σ : Aut) : σ x = x ∨ σ x = τ x ∨ σ x = ρ x := by
    by_cases b : σ x = x
    · exact .inl b
    have s := mem_erase.mpr ⟨b,(mem_orbit i).mpr ⟨σ,rfl⟩⟩
    right
    simpa [e] using s
  have no : τ (ρ x) ≠ ρ x := by rw [comm pos τ ρ hx]; exact ρ.injective.ne yx
  have ret : τ (ρ x) = x :=
    (all (ρ.trans τ)).resolve_right (not_or.mpr ⟨τ.injective.ne zx,no⟩)
  have next : τ (τ x) = ρ x := by
    refine ((all (τ.trans τ)).resolve_left ?_).resolve_left (τ.injective.ne yx)
    exact fun h => ne (τ.injective (h.trans ret.symm))
  rw [← next] at all
  exact ⟨τ,by rw [next,ret],yx.symm,τ.injective.ne yx.symm,next.symm ▸ zx,all⟩

/-- Lifting a generator of the action on the squares may introduce a sign.
Choose that sign once so that the resulting map has period three. -/
private theorem lift_cycle (pos : 0 < n) (hx : x ∈ R n)
    (deg : (minpoly ℤ (x^2)).natDegree = 3) :
    ∃ (τ : Aut) (T : ℂ → ℂ), (∀ z, T z ^2 = τ z ^2) ∧ (∀ z ∈ R n, T z ∈ R n) ∧ (∀ z, T (-z) = -T z) ∧
      (∀ σ : Aut, ∀ z ∈ R n, σ (T z) = T (σ z)) ∧ T (T (T x)) = x ∧
      x^2 ≠ T x ^2 ∧ T x ^2 ≠ T (T x)^2 ∧ T (T x)^2 ≠ x^2 ∧
      ∀ σ : Aut, σ x ^2 = x^2 ∨ σ x ^2 = T x ^2 ∨ σ x ^2 = T (T x)^2 := by
  obtain ⟨τ,e,a,b,c,all⟩ := cycle pos (pow_mem hx 2) deg
  simp only [map_pow] at e a b c all
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h|h
  · exact ⟨τ,τ,fun _ => rfl,fun _ hz => aut_mem hz τ,fun z => map_neg τ z,
      fun σ _ hz => comm pos σ τ hz,h,a,b,c,all⟩
  · refine ⟨τ,fun z => -τ z,fun _ => neg_sq _,fun _ hz => neg_mem (aut_mem hz τ),fun z => by simp,
      fun σ _ hz => by simp [comm pos σ τ hz],by simp [h],?_⟩
    simpa using And.intro a (And.intro b (And.intro c all))


theorem integers (pos : 0 < n) (hx : x ∈ R n)
    (deg : (minpoly ℤ (x^2)).natDegree = 3) :
    ∃ (τ : Aut) (y z : ℂ) (a b c k D : ℤ),
      y^2 = τ x ^2 ∧ z^2 = τ (τ x)^2 ∧
      (a:ℂ) = x^2+y^2+z^2 ∧ (b:ℂ) = x^2*y^2+y^2*z^2+z^2*x^2 ∧
      (c:ℂ) = x^2*y^2*z^2 ∧ (k:ℂ) = x*y+y*z+z*x ∧
      (D:ℂ) = (x^2-y^2)*(y^2-z^2)*(z^2-x^2) ∧ D ≠ 0 := by
  obtain ⟨τ,T,ts,mem,neg,commute,order,h₁,h₂,h₃,all⟩ := lift_cycle pos hx deg
  let y := T x
  let z := T y
  have fixed (f : ℂ → ℂ → ℂ → ℂ) (int : IsIntegral ℤ (f x y z))
      (map : ∀ σ : Aut, σ (f x y z) = f (σ x) (σ y) (σ z))
      (rot : ∀ u v w, f v w u = f u v w)
      (even : ∀ u v w, f (-u) (-v) (-w) = f u v w) :
      ∃ a : ℤ, (a : ℂ) = f x y z := by
    apply integer_of_fixed_complex int
    intro σ
    rw [map]
    unfold z y
    rw [commute σ _ (mem _ hx),commute σ _ hx]
    simp only [sq_eq_sq_iff_eq_or_eq_neg] at all
    rcases all σ with (e|e)|(e|e)|(e|e)
    · rw [e]
    · rw [e,neg,neg,even]
    · rw [e,order,rot x (T x) (T (T x))]
    · rw [e,neg,neg,even,order,rot x (T x) (T (T x))]
    · rw [e,order,rot (T x) (T (T x)) x,rot x (T x) (T (T x))]
    · rw [e,neg,neg,even,order,rot (T x) (T (T x)) x,rot x (T x) (T (T x))]
  have ix := integral pos hx
  have iy : IsIntegral ℤ y := integral pos (mem _ hx)
  have iz : IsIntegral ℤ z := integral pos (mem _ (mem _ hx))
  obtain ⟨a,ha⟩ := fixed (fun u v w => u^2+v^2+w^2)
    (((ix.pow 2).add (iy.pow 2)).add (iz.pow 2)) (by simp) (by intros; ring) (by simp)
  obtain ⟨b,hb⟩ := fixed (fun u v w => u^2*v^2+v^2*w^2+w^2*u^2)
    ((((ix.pow 2).mul (iy.pow 2)).add ((iy.pow 2).mul (iz.pow 2))).add ((iz.pow 2).mul (ix.pow 2)))
    (by simp) (by intros; ring) (by simp)
  obtain ⟨c,hc⟩ := fixed (fun u v w => u^2*v^2*w^2)
    (((ix.pow 2).mul (iy.pow 2)).mul (iz.pow 2)) (by simp) (by intros; ring) (by simp)
  obtain ⟨k,hk⟩ := fixed (fun u v w => u*v+v*w+w*u)
    (((ix.mul iy).add (iy.mul iz)).add (iz.mul ix)) (by simp) (by intros; ring) (by simp)
  obtain ⟨D,hD⟩ := fixed (fun u v w => (u^2-v^2)*(v^2-w^2)*(w^2-u^2))
    ((((ix.pow 2).sub (iy.pow 2)).mul ((iy.pow 2).sub (iz.pow 2))).mul ((iz.pow 2).sub (ix.pow 2)))
    (by simp) (by intros; ring) (by simp)
  refine ⟨τ,y,z,a,b,c,k,D,ts x,?_,ha,hb,hc,hk,hD,?_⟩
  · unfold z y
    rw [ts,← map_pow,ts,map_pow]
  · intro e
    exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h₁) (sub_ne_zero.mpr h₂))
      (sub_ne_zero.mpr h₃) (hD.symm.trans (by simp [e]))

end CatLib.CyclotomicMean.Cubic
