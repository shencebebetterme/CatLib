/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 12:41:51 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TameSubfield
public import CatLib.FusionCategory.Frobenius.CurveInertia

/-! # Finite models for curves over the algebraic closure of the constants -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
namespace Axis

open CatLib.Frobenius.External.Companion.Affine Affine.NormalExtension

variable {k F E : Type} [Field k] [Field F] [Field E] [Algebra F E]
    {V : ValuationSubring E} {t : E}

/-- Any finite collection of rational functions descends to a curve
with finite field of constants, compatibly with algebraic closures. -/
def Models (F E : Type) [Field F] [Field E] [Algebra F E] : Prop :=
  ∀ H : Set E, H.Finite → H ⊆ range (algebraMap F E) →
    ∃ (L : Type) (_ : Field L) (_ : CurveField L) (e : E ≃+* AlgebraicClosure L),
      e '' H ⊆ range (algebraMap L _) ∧
      range (algebraMap L _) ⊆ range (e ∘ algebraMap F E)

structure Line (k F : Type) [Field k] [Field F] [Algebra k E] [Algebra F E]
    (V : ValuationSubring E) (t : E) : Prop where
  trans : Transcendental k t
  parameter : Parameter V t
  constants : ∀ c : k, algebraMap k E c ∈ V
  rational : t ∈ range (algebraMap F E)
  base : ∀ c : k, algebraMap k E c ∈ range (algebraMap F E)
  orders : IntegralOrders F V t
  models : Models F E

theorem comap_small {L : Type} [Field L] (f : L →+* E) {x : L}
    (h : V.valuation (f x) < 1) : (V.comap f).valuation x < 1 := by
  by_contra! d
  rw [← map_one (V.comap f).valuation] at d
  obtain ⟨a,e⟩ := ((V.comap f).valuation_le_iff _ _).mp d
  apply h.not_ge
  rw [← map_one V.valuation]
  exact (V.valuation_le_iff _ _).mpr ⟨⟨f a.val,a.2⟩,by
    change f a.val * f x = 1
    rw [← map_mul,e,map_one]⟩

theorem transfer {L : Type} [Field L] (e : E ≃+* AlgebraicClosure L)
    (sub : range (algebraMap L _) ⊆ range (e ∘ algebraMap F E)) (g : stabilizing F V) :
    ∃ h : stabilizing L (V.comap e.symm.toRingHom), ∀ x, h.val (e x) = e (g.val x) := by
  let h : Gal(AlgebraicClosure L/L) :=
    { ((e.symm.trans g.val.toRingEquiv).trans e) with
      commutes' := by
        intro c
        obtain ⟨a,r⟩ := sub (mem_range_self c)
        change e (g.val (e.symm _)) = _
        rw [← r,comp_apply,e.symm_apply_apply,g.val.commutes] }
  have eq (y) : e.symm (h y) = g.val (e.symm y) := e.symm_apply_apply _
  refine ⟨⟨h,fun y => ?_,fun y m => ?_⟩,fun a => ?_⟩
  · change e.symm (h y) ∈ V ↔ e.symm y ∈ V
    rw [eq,g.property.1]
  · apply comap_small
    change V.valuation (e.symm _) < _
    rw [map_sub,eq]
    exact g.property.2 _ m
  change e (g.val (e.symm (e a))) = _
  rw [e.symm_apply_apply]

theorem restrict_image {R B : Type} [CommRing R] [Field B] (y : R →+* E) (i : B →+* E)
    (m : ∀ x, y x ∈ range i) : ∃ a : R →+* B, ∀ x, y x = i (a x) := by
  choose a h using show ∀ x, ∃ b, i b = y x from m
  exact ⟨{toFun := a
          map_zero' := i.injective (by rw [h,map_zero,map_zero])
          map_one' := i.injective (by rw [h,map_one,map_one])
          map_add' := fun x y => i.injective (by rw [h,map_add,map_add,h,h])
          map_mul' := fun x y => i.injective (by rw [h,map_mul,map_mul,h,h])},
          fun x => (h x).symm⟩

theorem Parameter.proper (v : Parameter V t) {L : Type} [Field L]
    (e : E ≃+* AlgebraicClosure L) (m : e t ∈ range (algebraMap L _)) :
    (V.comap e.symm.toRingHom).comap (algebraMap L _) ≠ ⊤ := by
  obtain ⟨a,h⟩ := m
  intro top
  have n : e.symm (algebraMap L _ a⁻¹) ∈ V := by
    change a⁻¹ ∈ (V.comap e.symm.toRingHom).comap (algebraMap L _)
    rw [top]; trivial
  rw [map_inv₀,h,map_inv₀,e.symm_apply_apply] at n
  have le := (V.valuation_le_one_iff _).mpr n
  rw [map_inv₀,inv_le_one₀ v.pos] at le
  exact v.small.not_ge le

open MvPolynomial

variable {J l : Type} [Finite J] [Field l] [Finite l] [Algebra k E]

theorem Line.inertia (d : Line k F V t) {P : NormalExtension (MvPolynomial J l)}
    {D : MvPolynomial J l} (y : P.S →+* E)
    (rat : ∀ r : MvPolynomial J l, y (algebraMap _ P.S r) ∈ range (algebraMap F E))
    (nz : y (algebraMap _ P.S D) ≠ 0) (g : stabilizing F V) :
    ∃ a ∈ P.curveInertia D, ∀ s, y (a • s) = g.val (y s) := by
  obtain ⟨a,act⟩ := P.transitive (g.val.toRingHom.comp y) y (by
    intro r
    obtain ⟨c,h⟩ := rat r
    rw [RingHom.comp_apply,← h]
    exact g.val.commutes c)
  let i := y.comp (algebraMap (MvPolynomial J l) P.S)
  let H := insert t (range (fun c => i (C c)) ∪ range (fun j => i (X j)))
  have sub : H ⊆ range (algebraMap F E) := by
    rintro _ (rfl|⟨_,rfl⟩|⟨_,rfl⟩)
    · exact d.rational
    · exact rat _
    exact rat _
  obtain ⟨L,_,cl,e,le,inv⟩ := d.models H (((Set.finite_range _).union (Set.finite_range _)).insert _) sub
  obtain ⟨h,r⟩ := transfer e inv g
  let j := e.toRingHom.comp i
  have m (b) : j b ∈ (algebraMap L (AlgebraicClosure L)).range := by
    induction b using MvPolynomial.induction_on with
    | C c => exact le ⟨_,.inr (.inl ⟨c,rfl⟩),rfl⟩
    | add a b u v => rw [map_add]; exact add_mem u v
    | mul_X a b u =>
      rw [map_mul]
      exact mul_mem u (le ⟨_,.inr (.inr ⟨b,rfl⟩),rfl⟩)
  obtain ⟨x,hx⟩ := restrict_image j (algebraMap L _) m
  refine ⟨a,⟨L,inferInstance,cl,x,e.toRingHom.comp y,V.comap e.symm.toRingHom,h.val,?_,hx,
    d.parameter.proper e (le ⟨_,.inl rfl,rfl⟩),h.property.1,h.property.2,?_⟩,act⟩
  · intro z
    have ne : e (y (algebraMap _ P.S D)) ≠ 0 := (map_ne_zero_iff _ e.injective).mpr nz
    exact ne ((hx D).trans (by rw [z,map_zero]))
  intro s
  change e (y (a • s)) = h.val (e (y s))
  rw [act,RingHom.comp_apply,r]
  rfl

end Axis

end CatLib.Frobenius.External.Companion.Specialization
