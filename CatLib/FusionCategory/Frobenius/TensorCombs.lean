/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 22:26:34 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LayoutRotation

/-! # Left-associated tensor frames and their marked cuts -/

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

/-- A tensor frame built successively from the left. The initial object
has zero strands, and every further step adds one strand. -/
inductive Comb (w : Adjustment s f) : {A : C} → Layout F A → (A ≅ A) → Prop where
  | start {A : C} {L : Layout F A} (x : A ≅ A) (e : L.size = 0) : Comb w L x
  | next {X Y : C} {L : Layout F X} (B : Layout F Y) {x : X ≅ X}
      (y : Y ≅ Y) (e : B.size = 1) (p : Comb w L x) : Comb w (L.join B) (w.join x y)

def line (F : I → C) (i : I) : Layout F (F i) := ⟨1,fun _ => i,(λ_ (F i)).inv⟩

def flat (F : I → C) (z : Fin n → I) : Layout F (word F z) := ⟨n,z,𝟙 _⟩

omit [Fintype I] [BraidedCategory C] in
theorem flat_more (F : I → C) (z : Fin n → I) (i : I) :
    flat F (ColoredBraid.append z i) = (flat F z).join (line F i) := by
  apply congrArg (Layout.mk (F := F) _ (ColoredBraid.append z i))
  change 𝟙 (word F z ⊗ F i) =
    (𝟙 (word F z) ⊗ₘ (λ_ (F i)).inv) ≫ (α_ _ _ _).inv ≫ (ρ_ _).hom ▷ F i
  rw [triangle_assoc_comp_right,tensorHom_comp_whiskerLeft,Iso.inv_hom_id,id_tensorHom_id]

omit [Fintype I] in
theorem comb (w : Adjustment s f) (F : I → C) (z : Fin n → I) :
    ∃ x, Comb w (flat F z) x := by
  induction n with
  | zero => exact ⟨_,.start (Iso.refl _) rfl⟩
  | succ n ih =>
    suffices ∀ v : Fin n → I, ∀ i, ∃ x, Comb w (flat F (ColoredBraid.append v i)) x by
      have e : ColoredBraid.append (z ∘ Fin.succ) (z 0) = z :=
        funext fun i => Fin.cases (by simp [ColoredBraid.append]) (by simp [ColoredBraid.append]) i
      rw [← e]
      exact this _ _
    intro v i
    obtain ⟨x,h⟩ := ih v
    rw [flat_more]
    exact ⟨_,.next _ (Iso.refl _) rfl h⟩

variable {w : Adjustment s f} {u : X ≅ X}

/-- A displayed split with tensor factors on the two sides of a specified cut. -/
def Opened (ρ : Representation ℂ (GroupOf r n) V) (w : Adjustment s f)
    (L : Layout F X) (i : ℕ) (u : X ≅ X) : Prop :=
  ∃ (A B : C) (P : Layout F A) (Q : Layout F B) (a : A ≅ A) (b : B ≅ B) (e : X ≅ A ⊗ B),
    P.size = i ∧ L = (P.join Q).pre F e.hom ∧
    Moves ρ L (Association.split (ordered r n) f 0 i L.size)
      u (e ≪≫ w.join a b ≪≫ e.symm)

theorem last_cut (ρ : Representation ℂ (GroupOf r n) V) (w : Adjustment s f)
    (L : Layout F X) (K : Layout F Y) (u : X ≅ X) (v : Y ≅ Y) (e : K.size = 1) :
    Opened ρ w (L.join K) L.size (w.join u v) := by
  refine ⟨X,Y,L,K,u,v,Iso.refl _,rfl,(Layout.pre_id _).symm,?_⟩
  rw [split_short (by change L.size+K.size ≤ _; omega)]
  intro Z R l p m y
  simp
end Cable


end CatLib.Frobenius.Growth
