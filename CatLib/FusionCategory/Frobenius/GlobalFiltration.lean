/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 23:42:13 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IntervalFiltration

/-! # Global semisimplicity permits normalization of a filtered frame -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion External.Companion.Weights Module Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000

namespace Association
open Spectrum Pencil
variable {n a b c d e i j r ℓ p : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
  {V : Type} [AddCommGroup V] [Module ℂ V] {U : End ℂ V} {f : FreePair}
  {D : Chart first (GroupOf r n)} {σ : GroupOf r n →ₜ* GroupOf r n}
  {ρ : Representation ℂ (GroupOf r n) V}

variable [FiniteDimensional ℂ V]


open Regular FusionMultiplicity.Rules.Slots

/-- If all group elements preserve the weight filtration of an
intertwiner, semisimplicity and the trace pairing force the
conjugation action on the image algebra to have weight zero. -/
theorem filtration_commutes {G : Type} [Group G] {τ : Representation ℂ G V} {α : G →* G}
    (h : τ.IsSemisimpleRepresentation) (i : IsUnit U) (e : ∀ g, U * τ g = τ (α g) * U)
    (b : ∀ X : imageAlgebra τ, ∀ t v, v ∈ above U t → X.val v ∈ above U t) (g : G) :
    Commute (radial U) (τ g) := by
  obtain ⟨L,rfl⟩ := i
  have q (g : G) : conjugation L (τ g) = τ (α g) := by
    change L.val * τ g * L.inv = _
    rw [e,mul_assoc,L.val_inv,mul_one]
  have m : imageAlgebra τ ≤ (imageAlgebra τ).comap (conjugation L) := by
    apply Algebra.adjoin_le
    rintro _ ⟨g,rfl⟩
    change conjugation L (τ g) ∈ imageAlgebra τ
    rw [q]
    exact Regular.mem _ _
  let u : End ℂ (imageAlgebra τ) := ((conjugation L).toLinearMap.comp
    (imageAlgebra τ).val.toLinearMap).codRestrict (imageAlgebra τ).toSubmodule fun X => m X.property
  have k (X : imageAlgebra τ) (v : V) : L.val (X.val v) = (u X).val (L.val v) := by
    change _ = (L.val * X.val * L.inv) (L.val v)
    rw [← End.mul_apply,← End.mul_apply,mul_assoc _ L.inv,L.inv_val,mul_one]

  have l : LowerBound u := lower_of_product (imageAlgebra τ).val.toLinearMap
    (T := L.val) (S := u) k (fun _ _ => Subtype.ext) L.isUnit b
  have c : ∀ X, (u X).val = changeBasis L L X.val := fun _ => rfl
  have d := balanced h c (f := 1) (by rwa [map_one,one_mul]) (by rwa [map_one,one_mul])
  rw [map_one,one_mul] at d
  apply LinearMap.ext
  intro v
  have a := multiply (imageAlgebra τ).val.toLinearMap (S := u) (T := L.val)
    (R := L.val) k ⟨τ g,Regular.mem τ g⟩ v
  rw [d,End.one_apply] at a
  exact a

theorem Bounds.normal (w : Bounds κ p ρ f) (k : Framed ρ f U)
    (t : Testing κ p r n D f σ) (s : ρ.IsSemisimpleRepresentation) :
    ∃ L : End ℂ V, Framed ρ f L ∧ radial L = 1 := by
  obtain ⟨A,e⟩ := radial_unit k.unit
  have h : A.inv * radial U = 1 := by rw [← e,A.inv_val]
  refine ⟨U * A.inv,⟨k.unit.mul A⁻¹.isUnit,?_⟩,Spectrum.normalize k.unit h⟩
  intro i j ij jn
  have d := k.fixes i j ij jn
  have q := filtration_commutes (α := σ.toMonoidHom) s k.unit (k.transport t w.cont)
    (w.invariant k) ((ordered r n).t i j)
  rw [← mul_assoc]
  apply d.mul_right
  apply A.mul_right_inj.mp
  rw [← mul_assoc, e,q.eq,← e,mul_assoc,A.val_inv,mul_one,← mul_assoc,A.val_inv,one_mul]

end Association

end CatLib.Frobenius.Growth
