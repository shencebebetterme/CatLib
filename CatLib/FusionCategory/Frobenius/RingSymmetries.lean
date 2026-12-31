/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 10:20:00 +08:00
-/
module

public import Mathlib.FieldTheory.Galois.IsGaloisGroup

/-! # Effective group actions on stable subrings -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Companion.Specialization
open Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {G R : Type} [Group G] [CommRing R] {ρ : G →* RingAut R}
    {S D T : Subring R}

def invariants (ρ : G →* RingAut R) : Subring R where
  carrier := {x | ∀ g, ρ g x = x}
  zero_mem' := fun g => map_zero _
  one_mem' := fun g => map_one _
  add_mem' := fun h t g => by rw [map_add,h g,t g]
  neg_mem' := fun h g => by rw [map_neg,h g]
  mul_mem' := fun h t g => by rw [map_mul,h g,t g]

theorem inv_mem {x : R} : x ∈ invariants ρ ↔ ∀ g, ρ g x = x := Iff.rfl

theorem inv_unit (u : Rˣ) (h : u.val ∈ invariants ρ) : (u⁻¹).val ∈ invariants ρ := by
  intro g
  have e : Units.map (ρ g).toMonoidHom u = u := Units.ext (h g)
  change (Units.map (ρ g).toMonoidHom (u⁻¹)).val = _
  rw [map_inv,e]

theorem inv_sat [CharZero R] [IsDomain R] (ρ : G →* RingAut R) (p : ℕ) [Fact p.Prime]
    (x : R) (h : (p:R)*x ∈ invariants ρ) : x ∈ invariants ρ := by
  intro g
  specialize h g
  rw [map_mul,map_natCast] at h
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) h

def Stable (ρ : G →* RingAut R) (S : Subring R) : Prop := ∀ g, ∀ x ∈ S, ρ g x ∈ S

namespace Stable

variable (a : Stable ρ S)

def action : G →* RingAut S where
  toFun g :=
    { toFun x := ⟨ρ g x.val,a g _ x.2⟩
      invFun x := ⟨ρ g⁻¹ x.val,a g⁻¹ _ x.2⟩
      left_inv x := Subtype.ext (by simp only [← RingAut.mul_apply,← map_mul,inv_mul_cancel,map_one,RingAut.one_apply])
      right_inv x := Subtype.ext (by simp only [← RingAut.mul_apply,← map_mul,mul_inv_cancel,map_one,RingAut.one_apply])
      map_mul' _ _ := Subtype.ext (map_mul _ _ _)
      map_add' _ _ := Subtype.ext (map_add _ _ _) }
  map_one' := RingEquiv.ext fun x => Subtype.ext (by simp)
  map_mul' g h := RingEquiv.ext fun x => Subtype.ext (by simp [map_mul])

theorem act (g : G) (x : S) : (a.action g x).val = ρ g x.val := rfl

theorem eq_iff (g h : G) : a.action g = a.action h ↔ ∀ x ∈ S, ρ g x = ρ h x := by
  constructor
  · exact fun e x u => congrArg Subtype.val (RingEquiv.congr_fun e ⟨x,u⟩)
  exact fun e => RingEquiv.ext fun x => Subtype.ext (e _ x.2)

theorem galois (sub : D ≤ S) (h : S ⊓ invariants ρ = D) :
    let _ := (Subring.inclusion sub).toAlgebra
    IsGaloisGroup a.action.range D S := by
  let _ := (Subring.inclusion sub).toAlgebra
  constructor
  · exact ⟨fun e => Subtype.ext (RingEquiv.ext fun x => e x)⟩
  · constructor
    rintro ⟨_,g,rfl⟩ d x
    have fix : d.val ∈ invariants ρ := (show D ≤ invariants ρ by rw [← h]; exact inf_le_right) d.2
    apply Subtype.ext
    change ρ g (d.val * x.val) = d.val * ρ g x.val
    rw [map_mul,fix g]
  constructor
  intro x m
  have e : x.val ∈ D := by
    rw [← h]
    exact ⟨x.2,fun g => congrArg Subtype.val (m (a.action.rangeRestrict g))⟩
  exact ⟨⟨x.val,e⟩,rfl⟩

theorem integral [Finite a.action.range] (sub : D ≤ S) (h : S ⊓ invariants ρ = D)
    {x : R} (hx : x ∈ S) : IsIntegral D x := by
  let _ := (Subring.inclusion sub).toAlgebra
  let _ : IsGaloisGroup a.action.range D S := a.galois sub h
  let _ := Algebra.IsInvariant.isIntegral D S a.action.range
  let f : S →ₐ[D] R := { S.subtype with commutes' := fun _ => rfl }
  exact (Algebra.IsIntegral.isIntegral (R := D) (⟨x,hx⟩ : S)).map f

theorem compare {K : Type} [CommRing K] {φ : G →* RingAut K} {U : Subring K}
    (b : Stable φ U) (r : R →+* K) (eq : ∀ g x, r (ρ g x) = φ g (r x))
    (onto : S.map r = U)
    (lift : ∀ g h, (∀ u ∈ U, φ g u = φ h u) → ∀ x ∈ S, ρ g x = ρ h x)
    (g h : G) : a.action g = a.action h ↔ b.action g = b.action h := by
  rw [a.eq_iff,b.eq_iff]
  refine ⟨fun m u hu => ?_,lift g h⟩
  rw [← onto] at hu
  obtain ⟨x,hx,rfl⟩ := hu
  rw [← eq,← eq,m x hx]

theorem equiv {L : Type} [Group L] (τ : G →* L)
    (eq : ∀ g h, a.action g = a.action h ↔ τ g = τ h) :
    ∃ e : a.action.range ≃* τ.range,
      ∀ g, e (a.action.rangeRestrict g) = τ.rangeRestrict g := by
  have f : a.action.rangeRestrict.ker ≤ τ.rangeRestrict.ker := by
    intro x hx
    apply Subtype.ext
    change τ x = 1
    rw [← map_one τ,← eq]
    rw [map_one]; exact congrArg Subtype.val (show a.action.rangeRestrict x = 1 from hx)
  let l := a.action.rangeRestrict.liftOfSurjective a.action.rangeRestrict_surjective
    ⟨τ.rangeRestrict,f⟩
  have e (g) : l (a.action.rangeRestrict g) = τ.rangeRestrict g :=
    by simp [l]
  have bij : Bijective l := by
    constructor
    · intro x y
      obtain ⟨g,rfl⟩ := a.action.rangeRestrict_surjective x
      obtain ⟨h,rfl⟩ := a.action.rangeRestrict_surjective y
      rw [e,e]
      exact fun u => Subtype.ext ((eq g h).mpr (congrArg Subtype.val u))
    intro y
    obtain ⟨g,rfl⟩ := τ.rangeRestrict_surjective y
    exact ⟨_,e g⟩
  exact ⟨MulEquiv.ofBijective l bij,e⟩

end Stable

end CatLib.Frobenius.External.Companion.Specialization
