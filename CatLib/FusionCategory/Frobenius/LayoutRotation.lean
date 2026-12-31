/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 22:25:13 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.IntervalCoordinates

/-! # The word evaluation is the exact change of tensor coordinates -/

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

variable [FiniteDimensional ℂ V]
  (t : BraidingTwist C) (ht : t.θ.hom.app (⨁ F) = 𝟙 _)
  (A : Layout F X) (B : Layout F Y) (D : Layout F Z)

include ht in
theorem rotation_operator (p : PlaceContinuous κ.toRingHom ρ) (s : System C κ)
    (w : PentagonWord f) {W : C} (R : Layout F W)
    (e : A.size+B.size+D.size+R.size=n)
    {q : (𝟙_ C ⟶ (((X ⊗ Y) ⊗ Z) ⊗ W)) →ₗ[ℂ] V}
    (m : Marked ρ (((A.join B).join D).join R) q) :
    Displays ρ q (Association.rotation (ordered r n) f 0 A.size
      (A.size+B.size) (A.size+B.size+D.size)) ((s.op X Y Z f).asHom ▷ W) := by
  have z : Positioned ρ ((A.join B).join D) 0 (tensorRight W) q := m.right R e
  have h := z.first_crossing t ht A B D
  have k := z.second_crossing t ht A B D
  rw [Nat.zero_add] at h k
  rw [← drop_twists _ w (by omega) (by omega) (by omega) (by omega)]
  refine Displays.profinite p (Four.map_continuous (tensorRight W) (s.cont X Y Z)) ?_ ?_ f
  · change Displays _ _ _ ((s.op X Y Z first).asHom ▷ W)
    rwa [s.x]
  change Displays _ _ _ ((s.op X Y Z second).asHom ▷ W)
  rwa [s.y]

include ht in
theorem rotate (p : PlaceContinuous κ.toRingHom ρ) (w : PentagonWord f)
    (G : Adjustment s f) (x : X ≅ X) (y : Y ≅ Y) (z : Z ≅ Z) :
    Moves ρ ((A.join B).join D) (Association.rotation (ordered r n) f 0 A.size
      (A.size+B.size) (A.size+B.size+D.size)) (G.join (G.join x y) z)
      (α_ X Y Z ≪≫ G.join x (G.join y z) ≪≫ (α_ X Y Z).symm) := by
  intro W R e q m v
  have l := G.join_rotation x y z
  have j := congrArg (· ≫ (α_ X Y Z).inv) l
  simp only [Category.assoc,Iso.hom_inv_id,Category.comp_id] at j
  rw [rotation_operator t ht A B D p s w R e m,Category.assoc,← comp_whiskerRight,j]
  rfl
end Cable


end CatLib.Frobenius.Growth
