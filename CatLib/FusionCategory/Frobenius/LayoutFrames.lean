/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 22:21:19 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AdjustedFolds
public import CatLib.FusionCategory.Frobenius.DiagonalPotentials
public import CatLib.FusionCategory.Frobenius.LayoutAction

/-! # Reading interval twists on an arbitrary parenthesization -/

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

/-- Tensor coordinates for interval twists. Strand offsets in the disk
start on the right, while the cuts of the ordered group start on the left. -/
def Marked (ρ : Representation ℂ (GroupOf r n) V)
    (L : Layout F X) (q : (𝟙_ C ⟶ X) →ₗ[ℂ] V) : Prop :=
  ∀ {i d} {u : X ⟶ X}, L.Acts i d u → ∀ y,
    ρ ((ordered r n).t (n-(i+d)) (n-i)) (q y) = q (y ≫ u)

variable {q : (𝟙_ C ⟶ X) →ₗ[ℂ] V} {u v z : X ≅ X}

theorem Marked.read (m : Marked ρ L q) {l : X ⟶ X} {x y : ℕ}
    (p : L.Acts i d l) (e : n-(i+d) = x) (k : n-i = y) (b : 𝟙_ C ⟶ X) :
    ρ ((ordered r n).t x y) (q b) = q (b ≫ l) := e ▸ k ▸ m p b

/-- A change in the displayed bracketing preserves the marking. -/
theorem Marked.rebase (m : Marked ρ L q) (e : X ≅ Y) (eq : L = K.pre F e.hom) :
    Marked ρ K (q.comp (Linear.rightComp ℂ _ e.inv)) := by
  subst L
  intro i d u p b
  change ρ _ (q (b ≫ e.inv)) = q ((b ≫ u) ≫ e.inv)
  rw [m (p.pre e)]
  simp

theorem marked_arrange [IsIso L.map] {w : Fin L.size → I}
    (x : GroupOn L.size) (e : w ∘ endpointPerm _ x = L.colors)
    (σ : Representation ℂ (Colored r w) (𝟙_ C ⟶ word F w))
    (act : ∀ g v, σ (projection r _ g) v = v ≫ coloredMove F w g)
    {ρ : Representation ℂ (GroupOf r L.size) (𝟙_ C ⟶ word F w)}
    (k : Association.discrete ρ = σ.comp (Cuts.chartMap r w x)) :
    Marked ρ L (L.arrange x e).toLinearMap := by
  intro i d u p b
  rw [ordered_t]
  change (Association.discrete ρ) (meridian r L.size _ _) _ = _
  rw [k]
  change σ (Cuts.loop r w x (L.size-(L.size-i)) (L.size-(L.size-(i+d)))) (L.arrange x e b) = _
  have bd := p.1
  rw [show L.size-(L.size-i)=i by omega,show L.size-(L.size-(i+d))=i+d by omega]
  exact Layout.interval_action r L x e σ act p b

/-- A group element changes one tensor frame to another. The assertion
includes arbitrary remaining factors to the right. -/
def Moves (ρ : Representation ℂ (GroupOf r n) V) (L : Layout F X)
    (g : GroupOf r n) (u v : X ≅ X) : Prop :=
  ∀ {Z : C} (R : Layout F Z), L.size + R.size = n →
    ∀ {p : (𝟙_ C ⟶ X ⊗ Z) →ₗ[ℂ] V}, Marked ρ (L.join R) p →
      ∀ y, ρ g (p (y ≫ u.hom ▷ Z)) = p (y ≫ v.hom ▷ Z)

theorem Moves.one : Moves ρ L 1 u u := by
  intro Z R e p m y
  rw [map_one,Module.End.one_apply]

theorem Moves.trans (e : Moves ρ L g u v) (k : Moves ρ L h v z) :
    Moves ρ L (h*g) u z := by
  intro Z R b p m y
  rw [map_mul,Module.End.mul_apply,e R b m,k R b m]

theorem Moves.pre {u v : Y ≅ Y} (h : Moves ρ K g u v) (e : X ≅ Y) :
    Moves ρ (K.pre F e.hom) g (e ≪≫ u ≪≫ e.symm) (e ≪≫ v ≪≫ e.symm) := by
  intro Z R b p m y
  have k := h R b (m.rebase (whiskerRightIso e Z) (Layout.pre_join _ _ _)) (y ≫ e.hom ▷ Z)
  simpa only [LinearMap.comp_apply,Linear.rightComp_apply,whiskerRightIso_inv,Iso.trans_hom,
    Iso.symm_hom,comp_whiskerRight,Category.assoc] using k
end Cable


end CatLib.Frobenius.Growth
