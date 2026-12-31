/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 04:38:56 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Deformation.GenericLocus

/-! # Fixed curves in a stable family of tuples
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Deformation
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 720000

open IsLocalRing
variable {I R : Type} [CommRing R] [IsLocalRing R] {ℓ : ℕ} [Fact ℓ.Prime]

def TestPoint.complex (φ : TestPoint R ℓ) (κ : ℂ ≃+* PadicAlgCl ℓ) : R →+* ℂ :=
  κ.symm.toRingHom.comp φ.eval

theorem unit_transfer {y z : I → R} (hz : residue R ∘ y = residue R ∘ z) {g : Poly I}
    (h : IsUnit (atPoint y g)) : IsUnit (atPoint z g) := by
  rw [← residue_ne_zero_iff_isUnit,map_at,← hz,← map_at]
  exact (h.map _).ne_zero

structure LocalOrbit (ℓ : ℕ) [Fact ℓ.Prime] (P : (I → ℂ) → Prop) (y : I → R) : Prop where
  varies : Varying y
  member : ∀ κ : ℂ ≃+* PadicAlgCl ℓ, ∀ φ : TestPoint R ℓ, P (φ.complex κ ∘ y)
  curve : ∀ (κ : ℂ ≃+* PadicAlgCl ℓ) (z : I → R), residue R ∘ y = residue R ∘ z →
    (∀ φ : TestPoint R ℓ, P (φ.complex κ ∘ z)) →
    (∀ φ : TestPoint R ℓ, φ.complex κ ∘ y ≠ φ.complex κ ∘ z) →
    ∃ (q : Ideal R) (_ : q.IsPrime), q < maximalIdeal R ∧ Curve (R ⧸ q) ∧
      CharP (R ⧸ q) ℓ ∧ Ideal.Quotient.mk q ∘ y = Ideal.Quotient.mk q ∘ z

variable [IsNoetherianRing R] [Finite (ResidueField R)] [CharP (ResidueField R) ℓ]
  [IsAdicComplete (maximalIdeal R) R]

theorem local_orbit [Finite I] {P : (I → ℂ) → Prop} {x : I → ℂ} {g : Poly I}
    (test : ∀ a, atPoint a g ≠ 0 → (P a ↔ Specializes x a))
    (F : Frame I) (rel : ∀ i, atPoint x (F.rel i) = 0)
    {p : Ideal R} [p.IsPrime] (avoid : (ℓ : R) ∉ p)
    (d : Nat.card F.coords < (maximalIdeal (R ⧸ p)).height)
    {y : I → R} (s : Specializes x y) (h : IsUnit (atPoint y g))
    (slope : ∀ i, IsUnit (atPoint y (F.slope i))) (v : Varying y) :
    LocalOrbit ℓ P y := by
  refine ⟨v,?_,?_⟩
  · intro κ φ
    apply (test _ _).mpr (s.map (φ.complex κ))
    rw [← map_at]
    exact (h.map _).ne_zero
  intro κ z u a b
  have hz := unit_transfer u h
  have m (i : I) : y i - z i ∈ maximalIdeal R := Ideal.Quotient.eq.mp (congrFun u i)
  have eq (φ : TestPoint R ℓ) (i : I) : atPoint (φ.eval ∘ z) (F.rel i) = 0 := by
    have r : atPoint (φ.complex κ ∘ z) g ≠ 0 := by
      rw [← map_at]
      exact (hz.map _).ne_zero
    have t := (test _ r).mp (a φ) _ (rel i)
    rw [← map_at,TestPoint.complex,RingHom.comp_apply,
      map_eq_zero_iff κ.symm.toRingHom κ.symm.injective,map_at] at t
    exact t
  have moves (φ : TestPoint R ℓ) : φ.eval ∘ y ≠ φ.eval ∘ z :=
    fun e => b φ (congrArg (fun f : I → PadicAlgCl ℓ => κ.symm ∘ f) e)
  obtain ⟨q,hq,_,w,c,l,o⟩ := fixed_curve avoid F d m (fun i => s _ (rel i)) slope eq moves
  exact ⟨q,hq,w,c,l,o⟩


/-- A nonempty stable locus has an integral model on which any
residually trivial move with no fixed ℓ-adic point has a nonconstant
equal-characteristic fixed curve. The extra polynomial can be used to
keep a frame determinant invertible. -/
theorem Stable.orbit [Finite I] {P : (I → ℂ) → Prop} (h : Stable P)
    {w : I → ℂ} (hw : P w) {D : Poly I} (nz : ∀ x, P x → atPoint x D ≠ 0) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsLocalRing R) (_ : IsNoetherianRing R)
      (_ : IsAdicComplete (maximalIdeal R) R) (_ : Finite (ResidueField R))
      (ℓ : ℕ) (_ : Fact ℓ.Prime) (_ : CharP (ResidueField R) ℓ)
      (x : I → ℂ) (y : I → R), 2 < ℓ ∧ P x ∧ Specializes x y ∧
      IsUnit (atPoint y D) ∧ LocalOrbit ℓ P y := by
  obtain ⟨x,g,ng,hx,test⟩ := h.generic hw
  obtain ⟨F,u,rel,sl⟩ := frame x
  let := Fintype.ofFinite I
  let a := g * D * ∏ i, F.slope i
  have t : atPoint x a ≠ 0 := by
    unfold a
    rw [map_mul,map_mul,map_prod]
    exact mul_ne_zero (mul_ne_zero ng (nz x hx)) (Finset.prod_ne_zero_iff.mpr fun i _ => sl i)
  obtain ⟨B,_,_,_,_,_,l,_,_,p,hp,y,b,n,d,s,k,v⟩ := spread u t
  unfold a at k
  rw [map_mul,map_mul,IsUnit.mul_iff,IsUnit.mul_iff,map_prod] at k
  have hs (i : I) : IsUnit (atPoint y (F.slope i)) :=
    isUnit_of_dvd_unit (Finset.dvd_prod_of_mem
      (fun i => atPoint y (F.slope i)) (Finset.mem_univ i)) k.2
  exact ⟨B,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    l,inferInstance,inferInstance,x,y,b,hx,s,k.1.2,local_orbit test F rel n d s k.1.1 hs v⟩
end CatLib.Frobenius.Deformation
