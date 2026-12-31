/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 22:21:57 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LayoutFrames

/-! # Extending a change of frame along a tensor product -/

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

variable {u v : X ≅ X} {q : (𝟙_ C ⟶ X) →ₗ[ℂ] V}

/-- The same element works at the same cuts when another factor
is adjoined on the right. The two final tensorators agree. -/
theorem Moves.front (e : Moves ρ L g u v) (w : Adjustment s f) (K : Layout F Y) (b : Y ≅ Y) :
    Moves ρ (L.join K) g (w.join u b) (w.join v b) := by
  intro Z R k p m y
  let A := α_ X Y Z
  let z := y ≫ (w.e X Y).hom ▷ Z ≫ ((X ◁ b.hom) ▷ Z) ≫ A.hom
  have t : L.size + (K.join R).size = n := (Nat.add_assoc L.size K.size R.size).symm.trans k
  have h := e (K.join R) t (m.rebase A (Layout.assoc L K R)) z
  change ρ g (p ((z ≫ u.hom ▷ (Y ⊗ Z)) ≫ A.inv)) =
    p ((z ≫ v.hom ▷ (Y ⊗ Z)) ≫ A.inv) at h
  have i (a : X ≅ X) : (z ≫ a.hom ▷ (Y ⊗ Z)) ≫ A.inv = y ≫ (w.join a b).hom ▷ Z := by
    unfold z A
    rw [w.join_hom]
    simp only [Category.assoc,associator_inv_naturality_left,Iso.hom_inv_id_assoc,
      tensorHom_def',comp_whiskerRight]
  rwa [i,i] at h

theorem Moves.apply (h : Moves ρ L g u v) (k : L.size = n) (m : Marked ρ L q)
    (y : 𝟙_ C ⟶ X) : ρ g (q (y ≫ u.hom)) = q (y ≫ v.hom) := by
  have e : L = (L.join (Layout.empty F)).pre F (ρ_ X).inv := by
    rw [Layout.join_empty,Layout.pre_pre,Iso.inv_hom_id,Layout.pre_id]
  have z := h (Layout.empty F) k (m.rebase (ρ_ X).symm e) (y ≫ (ρ_ X).inv)
  change ρ g (q (((y ≫ (ρ_ X).inv) ≫ u.hom ▷ 𝟙_ C) ≫ (ρ_ X).hom)) =
    q (((y ≫ (ρ_ X).inv) ≫ v.hom ▷ 𝟙_ C) ≫ (ρ_ X).hom) at z
  simpa only [Category.assoc,rightUnitor_naturality,Iso.inv_hom_id_assoc] using z

/-- The frame commutes with the indicated interval twist in the displayed parenthesization. -/
def Stabilizes (L : Layout F X) (i d : ℕ) (v : X ≅ X) : Prop :=
  ∃ l, L.Acts i d l ∧ v.hom ≫ l = l ≫ v.hom

theorem Stabilizes.front (p : Stabilizes L i d u) (w : Adjustment s f)
    (K : Layout F Y) (b : Y ≅ Y) :
    Stabilizes (L.join K) (K.size+i) d (w.join u b) := by
  obtain ⟨l,h,c⟩ := p
  exact ⟨_,h.front K,by rw [← tensorHom_id]; exact w.join_natural c (by simp)⟩

theorem Stabilizes.pre {v : Y ≅ Y} (p : Stabilizes K i d v) (e : X ≅ Y) :
    Stabilizes (K.pre F e.hom) i d (e ≪≫ v ≪≫ e.symm) := by
  obtain ⟨l,h,c⟩ := p
  exact ⟨_,h.pre e,by simp only [Iso.trans_hom,Iso.symm_hom,Category.assoc,Iso.inv_hom_id_assoc,
    reassoc_of% c]⟩

theorem Stabilizes.last (t : BraidingTwist C) (ht : t.θ.hom.app (⨁ F) = 𝟙 _)
    (L : Layout F X) (K : Layout F Y) (w : Adjustment s f) (a : X ≅ X) (b : Y ≅ Y) :
    Stabilizes (L.join K) 0 K.size (w.join a b) := by
  refine ⟨_,Layout.suffix t ht L K,?_⟩
  rw [← id_tensorHom]
  exact w.join_natural (by simp) (t.θ.hom.naturality b.hom)
end Cable


end CatLib.Frobenius.Growth
