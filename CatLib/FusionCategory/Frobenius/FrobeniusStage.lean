/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 09:49:34 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.FrobeniusExpansion
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Successive rings of lifts in mixed characteristic -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {J R K : Type} [CommRing R] [CommRing K]
    {p : ℕ} [Fact p.Prime] {A : Subring R} {z : J → R} {a : R}

/-- One step from the functions modulo p to functions modulo the next
power. The coordinate lifts remain the same at every stage. -/
def step (p : ℕ) (z : J → R) (A : Subring R) : Subring R :=
  Subring.closure (range z ∪ {x | ∃ a ∈ A, a^p = x} ∪ {x | ∃ b ∈ A, (p : R) * b = x})

omit [Fact p.Prime] in
theorem step_le {B : Subring R} (h : ∀ j, z j ∈ B) (e : ∀ x ∈ A, x^p ∈ B)
    (m : ∀ x ∈ A, (p : R) * x ∈ B) : step p z A ≤ B := by
  apply Subring.closure_le.mpr
  rintro _ ((⟨i,rfl⟩|⟨x,hx,rfl⟩)|⟨x,hx,rfl⟩)
  · exact h i
  · exact e x hx
  exact m x hx

omit [Fact p.Prime] in
theorem step_coord (p) (A : Subring R) (z : J → R) (j) : z j ∈ step p z A :=
  Subring.subset_closure (.inl (.inl ⟨j,rfl⟩))

omit [Fact p.Prime] in
theorem step_pow (p : ℕ) (z : J → R) (h : a ∈ A) : a^p ∈ step p z A :=
  Subring.subset_closure (.inl (.inr ⟨a,h,rfl⟩))

omit [Fact p.Prime] in
theorem step_mul (p : ℕ) (z : J → R) (h : a ∈ A) : (p : R)*a ∈ step p z A :=
  Subring.subset_closure (.inr ⟨a,h,rfl⟩)

omit [Fact p.Prime] in
theorem step_sub (p : ℕ) (h : ∀ j, z j ∈ A) : step p z A ≤ A :=
  step_le h (fun _ hx => A.pow_mem hx _) fun _ hx => A.mul_mem (natCast_mem A _) hx

omit [Fact p.Prime] in
theorem step_image {B : Subring R} (r : R →+* K) (hp : (p : K) = 0) :
    (step p z B).map r = Subring.closure (range (r ∘ z) ∪ {y | ∃ a ∈ B.map r, a^p = y}) := by
  let L := Subring.closure (range (r ∘ z) ∪ {y | ∃ a ∈ B.map r, a^p = y})
  apply le_antisymm
  · apply Subring.map_le_iff_le_comap.mpr
    apply step_le
    · exact fun j => Subring.subset_closure (.inl ⟨j,rfl⟩)
    · intro x hx
      rw [Subring.mem_comap,map_pow]
      exact Subring.subset_closure (.inr ⟨_,⟨x,hx,rfl⟩,rfl⟩)
    intro x _
    rw [Subring.mem_comap,map_mul,map_natCast,hp,zero_mul]
    exact L.zero_mem
  apply Subring.closure_le.mpr
  rintro _ (⟨j,rfl⟩|⟨_,⟨a,ha,rfl⟩,rfl⟩)
  · exact ⟨_,step_coord _ _ _ _,rfl⟩
  exact ⟨_,step_pow _ _ ha,map_pow _ _ _⟩

open Ideal.Quotient

variable [Fintype J] [CharP K p]

theorem kill_mod (r : R →+* K)
    (ind : Independent p (r ∘ z) r.range)
    (nil : ∀ b : R, r b = 0 → (p : R) ∣ b^p)
    (h : a ∈ step p z ⊤) (e : r a = 0) : (p : R) ∣ a := by
  let I := Ideal.span {(p : R)}
  let q := Ideal.Quotient.mk I
  have eq (b : R) : q b = 0 ↔ (p : R) ∣ b := eq_zero_iff_mem.trans Ideal.mem_span_singleton
  have span : ∀ b ∈ I, r b = 0 := by
    intro b hb
    obtain ⟨s,rfl⟩ := Ideal.mem_span_singleton.mp hb
    rw [map_mul,map_natCast,CharP.cast_eq_zero,zero_mul]
  let l := Ideal.Quotient.lift I r span
  have sub : l.range ≤ r.range := by
    rintro _ ⟨b,rfl⟩
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨x,rfl⟩
  have hp : (p : R ⧸ I) = 0 := (map_natCast q p).symm.trans ((eq _).mpr dvd_rfl)
  have : CharP (R ⧸ I) p := by
    constructor
    intro n
    exact ⟨fun h => (CharP.cast_eq_zero_iff K p n).mp
      ((map_natCast l n).symm.trans ((congrArg l h).trans (map_zero _))),
      fun h => by obtain ⟨b,rfl⟩ := h; rw [Nat.cast_mul,hp,zero_mul]⟩
  have u : (step p z ⊤).map q ≤ pieces p (q ∘ z) := by
    rw [step_image q hp]
    apply Subring.closure_le.mpr
    rintro _ (⟨j,rfl⟩|⟨b,_,rfl⟩)
    · exact Expanded.coord _
    exact Expanded.pow _
  apply (eq a).mp
  apply Independent.kill (z := q ∘ z) (p := p) l _ _ (u ⟨a,h,rfl⟩) e
  · exact fun b m => ind b (fun i => sub (m i))
  intro b hb
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_pow]
  exact (eq _).mpr (nil x hb)

omit [Fintype J] [Fact p.Prime] in
theorem step_tower (p : ℕ) (h : ∀ j, z j ∈ A) :
    step p z A = (step p (fun j => (⟨z j,h j⟩ : A)) ⊤).map A.subtype := by
  apply le_antisymm
  · apply step_le
    · exact fun j => ⟨_,step_coord _ _ _ j,rfl⟩
    · exact fun x m => ⟨_,step_pow _ _ (Subring.mem_top (⟨x,m⟩ : A)),map_pow _ _ _⟩
    intro x m
    refine ⟨_,step_mul _ _ (Subring.mem_top (⟨x,m⟩ : A)),?_⟩
    rw [map_mul,map_natCast]
    rfl
  apply Subring.map_le_iff_le_comap.mpr
  apply step_le
  · exact fun j => step_coord _ _ _ j
  · exact fun x _ => step_pow _ _ x.property
  intro x _
  rw [Subring.mem_comap,map_mul,map_natCast]
  exact step_mul _ _ x.property

theorem divide_step (r : R →+* K) (h : ∀ j, z j ∈ A)
    (ind : Independent p (r ∘ z) (A.map r))
    (nil : ∀ b ∈ A, r b = 0 → ∃ x ∈ A, b^p = (p : R)*x)
    (m : a ∈ step p z A) (e : r a = 0) : ∃ b ∈ A, a = (p : R) * b := by
  rw [step_tower p h] at m
  obtain ⟨x,hx,rfl⟩ := m
  let u (j) : A := ⟨z j,h j⟩
  let t := r.comp A.subtype
  have i : Independent p (t ∘ u) t.range := by
    refine fun b m => ind b fun j => ?_
    obtain ⟨y,hy⟩ := m j
    exact ⟨y,y.property,hy⟩
  have n (b) (hb : t b = 0) : (p : A) ∣ b^p := by
    obtain ⟨y,m,u⟩ := nil b b.property hb
    refine ⟨⟨y,m⟩,Subtype.ext ?_⟩
    change A.subtype (b^p) = A.subtype ((p : A)*⟨y,m⟩)
    rw [map_pow,map_mul,map_natCast]
    exact u
  obtain ⟨b,eb⟩ := kill_mod t i n hx e
  exact ⟨b,b.property,by rw [eb,map_mul,map_natCast]; rfl⟩

end CatLib.Frobenius.External.Companion.Specialization
