/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 22:28:06 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.OpeningCombs

/-! # One tensor frame stabilizes each prescribed interval after splitting -/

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

variable {w : Adjustment s f} {u : X ≅ X}

variable [FiniteDimensional ℂ V] (t : BraidingTwist C) (ht : t.θ.hom.app (⨁ F) = 𝟙 _)
    (p : PlaceContinuous κ.toRingHom ρ) (z : PentagonWord f)

local notation "T" => ordered r n

include ht in
omit [FiniteDimensional ℂ V] in
theorem Opened.stable (m : Opened ρ w L i u) :
    ∃ v, Moves ρ L (Association.split T f 0 i L.size) u v ∧ Stabilizes L 0 (L.size-i) v := by
  obtain ⟨A,B,U,W,x,y,b,rfl,rfl,h⟩ := m
  refine ⟨_,h,?_⟩
  have k := (Stabilizes.last t ht U W w x y).pre b
  rwa [show (Layout.pre F (U.join W) b.hom).size - U.size = W.size from
    Nat.add_sub_cancel_left _ _]

include ht p z in
theorem Comb.stable (h : Comb w L u) (ij : i < j) (jl : j ≤ L.size) :
    ∃ v, Moves ρ L (Association.split T f 0 i j) u v ∧ Stabilizes L (L.size-j) (j-i) v := by
  induction h with
  | start _ e => omega
  | @next X Y L K u v e h ih =>
    rcases jl.eq_or_lt with rfl|k
    · rw [Nat.sub_self]
      exact Opened.stable t ht (Comb.opened t ht p z (.next K v e h) ij)
    change j < L.size+K.size at k
    obtain ⟨x,m,l⟩ := ih (by omega)
    refine ⟨_,m.front w K v,?_⟩
    rw [show (L.join K).size - j = K.size + (L.size-j) by
      change L.size+K.size-j=_; omega]
    exact l.front w K v

theorem trivial_interval (r n i : ℕ) : (ordered r n).t i i = 1 := by
  rw [ordered_t,meridian,Association.band,Cuts.between,dite_eq_right (by omega),map_one,map_one]

variable (e : (𝟙_ C ⟶ X) ≃ₗ[ℂ] V)
omit [BraidedCategory C] [FiniteDimensional ℂ V] in
def frame (u : X ≅ X) : V ≃ₗ[ℂ] V :=
  (e.symm.trans (Linear.homCongr ℂ (Iso.refl _) u)).trans e

omit [BraidedCategory C] [FiniteDimensional ℂ V] in
theorem frame_apply (u : X ≅ X) (v : 𝟙_ C ⟶ X) : frame e u (e v) = e (v ≫ u.hom) := by
  simp [frame,Linear.homCongr_apply]

include ht p z in
theorem Comb.framed (k : L.size = n) (m : Marked ρ L e.toLinearMap) (h : Comb w L u) :
    Association.Framed ρ f (frame e u).toLinearMap := by
  refine ⟨(Module.End.isUnit_iff _).mpr (frame e u).bijective,?_⟩
  intro i j ij jn
  rcases ij.eq_or_lt with rfl|ij
  · rw [trivial_interval,map_one]; exact Commute.one_left _
  obtain ⟨v,b,l,a,c⟩ := h.stable t ht p z ij (jn.trans k.ge)
  have r₀ (y : 𝟙_ C ⟶ X) : ρ ((T).t i j) (e y) = e (y ≫ l) :=
    m.read a (by omega) (by omega) y
  have r₁ (y : 𝟙_ C ⟶ X) :
      ρ (Association.split T f 0 i j) (e (y ≫ u.hom)) = e (y ≫ v.hom) := b.apply k m y
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := e.surjective x
  change ρ ((T).t i j) (ρ _ (frame e u (e y))) = ρ _ (frame e u (ρ ((T).t i j) (e y)))
  rw [r₀,frame_apply,frame_apply,r₁,r₁,r₀,Category.assoc,Category.assoc,c]
end Cable


end CatLib.Frobenius.Growth
