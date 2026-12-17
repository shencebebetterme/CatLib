/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 06:29:04 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PresentedNorm
public import CatLib.FusionCategory.Frobenius.PresentationCover

/-! # Recovering the original word operations inside presented sums -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.FusionTree
open CategoryTheory MonoidalCategory FusionCenter Module Limits
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {C : Type*} [Category* C] {I S : Type} {L : I → C}
    {k : Type} [Field k] [FusionCategory k C]
open scoped MonoidalCategory
namespace Presentations
variable (P : Presentations k L)
    {d : FusionTree I × FusionTree I → ℕ} {a : Lattice k L d}
    {p : PivotalStructure C} {δ : k} {ar : S → Arrow L} {w : AbsoluteValue k ℝ≥0}
    (hw : IsNonarchimedean w) (hδ : δ ≠ 0) (hd : w δ ≤ 1)
    (h : WordLattice p δ ar w a)

def embed (x : FusionTree I) : Obj P := tag P _ (SumFrame.one (k := k) L x)

def lift {x y : FusionTree I} (f : x.obj L ⟶ y.obj L) : embed P x ⟶ embed P y :=
  InducedCategory.homMk f

include hw hδ hd h in
theorem size_lift (x y : FusionTree I) (f : x.obj L ⟶ y.obj L) :
    (sourceNorm P hw hδ hd h).r (lift P (x := x) (y := y) f) = a.sizes w x y f :=
  SumFrame.one_norm a w x y f

def join (x y : FusionTree I) : embed P (node x y) ≅ embed P x ⊗ embed P y :=
  InducedCategory.isoMk (Iso.refl (x.obj L ⊗ y.obj L))

include hw hδ hd h in
theorem size_join (x y : FusionTree I) :
    (sourceNorm P hw hδ hd h).r (join P x y).hom ≤ 1 ∧
    (sourceNorm P hw hδ hd h).r (join P x y).inv ≤ 1 := by
  have eq : layout P (embed P x ⊗ embed P y) = layout P (embed P (node x y)) := by
    change SumFrame.tensor (SumFrame.one (k := k) L x) (SumFrame.one (k := k) L y) =
      SumFrame.one (k := k) L (node x y)
    simp only [SumFrame.tensor,SumFrame.one,id_tensorHom_id]
  have he := SumFrame.identity (layout P (embed P (node x y))) h
  change SumFrame.norm _ (layout P (embed P x ⊗ embed P y)) a w (𝟙 _) ≤ 1 ∧
    SumFrame.norm (layout P (embed P x ⊗ embed P y)) _ a w (𝟙 _) ≤ 1
  rw [eq]
  exact ⟨he,he⟩

def Supports (ar : S → Arrow L) (δ : k) (n : SourceNorm (pivot P p) w) : Prop :=
  n.K = (w δ)⁻¹ ∧
    (∀ x y, n.r (join P x y).hom ≤ 1 ∧ n.r (join P x y).inv ≤ 1) ∧
    ∀ s, n.r (lift P (x := (ar s).src) (y := (ar s).tgt) (ar s).hom) ≤ 1

include hw hδ hd h in
theorem supports : Supports P ar δ (sourceNorm P hw hδ hd h) := by
  refine ⟨rfl,size_join P hw hδ hd h,fun s => ?_⟩
  rw [size_lift]
  exact h.fixed s

end Presentations
end CatLib.Frobenius.FusionTree
