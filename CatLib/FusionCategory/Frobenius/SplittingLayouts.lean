/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 22:30:56 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PairCorrections

/-! # Splitting on overlapping intervals in every tensor layout -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth
open External.Companion Function Set
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 860000


namespace Cable
open CategoryTheory MonoidalCategory BraidedCategory ArtinBraid
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

variable {C : Type*} [Category.{0} C] [FusionCategory ℂ C] [BraidedCategory C]
  {ℓ : ℕ} [Fact ℓ.Prime] {κ : ℂ ≃+* PadicAlgCl ℓ}
  {A B D X Y Z : C}

open Association Disk Sphere ColoredBraid Limits
attribute [local instance] Abelian.hasFiniteBiproducts finite_end

variable {I : Type*} [Fintype I] {F : I → C} {L : Layout F X} {K : Layout F Y}
    {n r i j a b c d : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (GroupOf r n) V} {f : FreePair} {s : System C κ}
    {g h : GroupOf r n} {t : BraidingTwist C}

open Spectrum Boundary
variable [FiniteDimensional ℂ V] (p : PlaceContinuous κ.toRingHom ρ)
    (t : BraidingTwist C) (ht : t.θ.hom.app (⨁ F) = 𝟙 _)
    (s : System C κ) (ss : MixedSplitting C)
    (A : Layout F X) (B : Layout F Y) (D : Layout F Z)
    {U W : C}

local notation "T" => ordered r n

include p ht ss s in
theorem Positioned.splitting
    (e : (𝟙_ C ⟶ (U ⊗ ((X ⊗ Y) ⊗ Z)) ⊗ W) ≃ₗ[ℂ] V)
    (m : Positioned ρ ((A.join B).join D) a (tensorLeft U ⋙ tensorRight W) e.toLinearMap) :
    (pair ρ (crossing T a (a+A.size) (a+A.size+B.size))
      (crossing T (a+A.size) (a+A.size+B.size) (a+A.size+B.size+D.size))).IsSemisimpleRepresentation := by
  let H := tensorLeft U ⋙ tensorRight W
  let q := (H.mapEnd _).comp (s.op X Y Z)
  let l := crossing T a (a+A.size) (a+A.size+B.size)
  let k := crossing T (a+A.size) (a+A.size+B.size) (a+A.size+B.size+D.size)
  have x : Displays ρ e.toLinearMap l (q first).asHom := by
    change Displays _ _ _ (H.map (s.op _ _ _ _).asHom)
    rw [s.x]; exact m.first_crossing t ht A B D
  have y : Displays ρ e.toLinearMap k (q second).asHom := by
    change Displays _ _ _ (H.map (s.op _ _ _ _).asHom)
    rw [s.y]; exact m.second_crossing t ht A B D
  have c : PlaceContinuous κ.toRingHom (pair ρ l k) := p.comp (evaluate _ _).continuous
  apply (discrete_ss c).mpr
  refine (semisimple_intertwiner _ _ e.toLinearMap e.bijective ?_).mp (exterior ss X Y Z U W)
  intro j v
  have h := Displays.word q x y j v
  have d : (q (External.Companion.incl _ j)).asHom = H.map (letters X Y Z j).asHom := by
    change H.map (s.op _ _ _ _).asHom = _
    rw [s.discrete]
  rw [d] at h
  exact h.symm

include p ht ss s in
theorem in_layout (hr : 0 < r) (P : Layout F U) (R : Layout F W)
    (e : (𝟙_ C ⟶ (U ⊗ ((X ⊗ Y) ⊗ Z)) ⊗ W) ≃ₗ[ℂ] V)
    (m : Marked ρ ((P.join ((A.join B).join D)).join R) e.toLinearMap)
    (ha : P.size = a) (hb : A.size = b-a) (hc : B.size = c-b)
    (hd : D.size = d-c) (he : R.size = n-d)
    (ab : a < b) (bc : b < c) (cd : c < d) (dn : d ≤ n) :
    (pair ρ ((T).t a c) ((T).t b d)).IsSemisimpleRepresentation := by
  have k := Positioned.splitting (s := s) p t ht ss A B D e (a := P.size)
    (m.both P R (by simp only [Layout.join]; omega))
  rw [show P.size+A.size+B.size+D.size=d by omega,
    show P.size+A.size+B.size=c by omega,show P.size+A.size=b by omega,ha] at k
  exact clean_pair p hr ab bc cd dn k
end Cable


end CatLib.Frobenius.Growth
