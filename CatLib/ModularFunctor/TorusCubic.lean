/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 19:46:23 +08:00
-/
module

public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.GroupExtension.Basic
public import Mathlib.Tactic.Group
public import CatLib.ModularFunctor.SurfaceBlocks

/-! # The cubic presentation of the one-holed torus -/

@[expose] public section
namespace CatLib.ModularFunctor
open PresentedGroup

/-- In every target group the BK relation on `s,t` is equivalent to the
three-strand braid relation on `u=t⁻¹, v=t s t`. The inverse substitution
is `s=u v u, t=u⁻¹`. -/
def torusBraidGenerators (G : Type*) [Group G] :
    {p : G × G // (p.1 * p.2)^3 = p.1^2} ≃
    {p : G × G // p.1 * p.2 * p.1 = p.2 * p.1 * p.2} where
  toFun := fun ⟨⟨s,t⟩, h⟩ => ⟨(t⁻¹, t*s*t), by
    change (s*t)^3 = s^2 at h
    change t⁻¹ * (t*s*t) * t⁻¹ = (t*s*t) * t⁻¹ * (t*s*t)
    apply mul_left_cancel (a := s)
    calc
      _ = s^2 := by simp [pow_succ, mul_assoc]
      _ = (s*t)^3 := h.symm
      _ = _ := by simp [pow_succ, mul_assoc]⟩
  invFun := fun ⟨⟨u,v⟩, h⟩ => ⟨(u*v*u, u⁻¹), by
    change u*v*u = v*u*v at h
    change (u*v*u*u⁻¹)^3 = (u*v*u)^2
    calc
      _ = (u*v*u)*(v*u*v) := by simp [pow_succ, mul_assoc]
      _ = _ := by rw [← h, sq]⟩
  left_inv := by rintro ⟨⟨s,t⟩,h⟩; apply Subtype.ext; apply Prod.ext <;> dsimp <;> group
  right_inv := by rintro ⟨⟨u,v⟩,h⟩; apply Subtype.ext; apply Prod.ext <;> dsimp <;> group

/-- The single relator for `s=false` and `t=true`. -/
def torusCubicRelators : Set (FreeGroup Bool) :=
  {(FreeGroup.of false * FreeGroup.of true)^3 * (FreeGroup.of false ^ 2)⁻¹}

/-- The algebraically presented one-holed torus group. -/
abbrev TorusCubicGroup := PresentedGroup torusCubicRelators

/-- Every central extension of the cubic presentation splits. The defect of
the lifted cubic relation belongs to the central kernel. Multiplying the
lift of `s` by this defect corrects the relation because `3−2=1`. -/
theorem torusCubic_centralExtension_splits {N H : Type*} [Group N] [Group H]
    (E : GroupExtension N H TorusCubicGroup) (center : ∀ n a, Commute (E.inl n) a) :
    Nonempty E.Splitting := by
  let s : TorusCubicGroup := of false
  let t : TorusCubicGroup := of true
  have rel : (s*t)^3 = s^2 := by
    let q := mk torusCubicRelators
    let x := FreeGroup.of false
    let y := FreeGroup.of true
    change (q x * q y)^3 = (q x)^2
    rw [← q.map_mul, ← q.map_pow, ← q.map_pow]
    exact mk_eq_mk_of_mul_inv_mem (x := (x*y)^3) (y := x^2) (by rfl)
  obtain ⟨a,ha⟩ := E.rightHom_surjective s
  obtain ⟨b,hb⟩ := E.rightHom_surjective t
  have mem : a^2 * ((a*b)^3)⁻¹ ∈ E.inl.range := by
    rw [E.range_inl_eq_ker_rightHom, MonoidHom.mem_ker]
    simp [ha, hb, rel]
  obtain ⟨n, hn⟩ := mem
  have fix : E.inl n * (a*b)^3 = a^2 := by rw [hn]; group
  let v : Bool → H := fun i => if i then b else E.inl n * a
  have ok (r) (hr : r ∈ torusCubicRelators) : FreeGroup.lift v r = 1 := by
    obtain rfl : r = _ := Set.mem_singleton_iff.mp hr
    simp only [map_mul, map_pow, map_inv, FreeGroup.lift_apply_of]
    change (E.inl n * a * b)^3 * ((E.inl n * a)^2)⁻¹ = 1
    suffices he : (E.inl n * a * b)^3 = (E.inl n * a)^2 by rw [he, mul_inv_cancel]
    rw [mul_assoc, (center n (a*b)).mul_pow, (center n a).mul_pow, pow_succ (E.inl n) 2,
      mul_assoc, fix]
  let σ := PresentedGroup.toGroup ok
  have idcomp : E.rightHom.comp σ = MonoidHom.id _ := by
    apply PresentedGroup.ext
    intro i
    cases i <;> simp [σ,v,ha,hb,s,t]
  exact ⟨{ σ with rightInverse_rightHom := fun x => DFunLike.congr_fun idcomp x }⟩

/-- Eliminating `c` from the lifted one-holed torus presentation leaves
the ordinary cubic relation and a freely chosen central generator `γ`.
The inverse boundary lift is uniquely `γ s²`. -/
theorem torusLift_eliminate_boundary {G : Type*} [Group G] (s t γ : G)
    (cubic : (s*t)^3 = s^2) (hs : Commute γ s) (ht : Commute γ t) :
    ∃! c : G, s^2 = γ⁻¹*c ∧ Commute c s ∧ Commute c t ∧ Commute c γ := by
  refine ⟨γ*s^2, ?_, ?_⟩
  · exact ⟨(inv_mul_cancel_left γ _).symm, hs.mul_left ((Commute.refl s).pow_left 2),
      ht.mul_left (square_commutes_of_torus_relation s t cubic),
      (Commute.refl γ).mul_left ((hs.pow_right 2).symm)⟩
  · rintro c ⟨h, _⟩
    rw [h, mul_inv_cancel_left]

end CatLib.ModularFunctor
