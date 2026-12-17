/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 08:01:38 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.SumCrossings
public import CatLib.TensorCategory.Ribbon.Pullback

/-! # Integral Drinfeld isomorphisms in a braided lift -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.FusionTree
open CategoryTheory MonoidalCategory FusionCenter Module Limits
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k : Type} [Field k] {C D : Type*} [Category* C] [Category* D] [FusionCategory k C]
    [MonoidalCategory D] {I S : Type} {L : I → C}
    {d : FusionTree I × FusionTree I → ℕ} {a : Lattice k L d}
    {p : PivotalStructure C} {δ : k} {ar : S → Arrow L} {w : AbsoluteValue k ℝ≥0}

namespace SumFrame
variable [BraidedCategory C] [BraidedCategory D]
variable (F : D ⥤ C) [F.Braided] {X Y Z U : D}
    (x : SumFrame L (F.obj X)) (y : SumFrame L (F.obj Y))
    (z : SumFrame L (F.obj Z)) (t : SumFrame L (F.obj U))
    {u : FusionTree I} (e : u.obj L ≅ 𝟙_ C)

variable (h : WordLattice p δ ar w a) (hw : IsNonarchimedean w)
    (c : Associators L a w) (b : Unitors u e a w) (v : Crossings L a w)

include v in
theorem mapped_cross :
    Small F (product F x y) (product F y x) h (β_ X Y).hom := by
  rw [Small,product,product,norm_along,μIso_hom,μIso_inv,Functor.map_braiding,
    Category.assoc,Category.assoc,μ_δ,Category.comp_id,μ_δ_assoc]
  exact cross_hom x y h v

variable [RigidCategory D] (r : ∀ i, Partner L i) (hc : DualBounds r e a w)

include hw c b v hc in
theorem mapped_drinfeld :
    Small F x (dualImage F r (Xᘁ : D) (dualImage F r X x)) h (drinfeldIso X).hom :=
  mapped_comparison F (dualImage F r X x) x _ e h hw c b
    (p₁ := BraidedCategory.exactPairing_swap X (Xᘁ : D))
    (mapped_comp F _ _ _ h hw (mapped_cross F x (dualImage F r X x) h v)
      (mapped_eval F x e h r hc))
    (mapped_cup F (dualImage F r X x) e h r hc)

theorem twist_inverse (G : C ≌ D) [G.functor.Braided] (s : RibbonStructure D) (X : D) :
    G.inverse.map (s.θ.hom.app X) = (s.pullback G.functor).θ.hom.app (G.inverse.obj X) := by
  apply G.functor.map_injective
  rw [RibbonStructure.map_pullback]
  apply (cancel_mono (G.counitIso.app X).hom).mp
  exact (G.counit.naturality (s.θ.hom.app X)).trans (s.θ.hom.naturality (G.counit.app X))

end SumFrame
end CatLib.Frobenius.FusionTree
