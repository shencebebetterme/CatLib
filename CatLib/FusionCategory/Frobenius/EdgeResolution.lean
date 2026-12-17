/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 05:59:18 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Tangle
public import CatLib.FusionCategory.Frobenius.BundleLoop
public import CatLib.FusionCategory.Frobenius.BundleJoin
import CatLib.TensorCategory.Pivotal.PivotalIntegrality

/-! # The two edge rules for ribbon expansions -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Contraction
open CategoryTheory MonoidalCategory BraidedCategory FusionCenter
open scoped NNReal Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {C : Type*} [Category* C] {k : Type} [Field k] [FusionCategory k C]
    [BraidedCategory C]
open scoped MonoidalCategory
variable {p : PivotalStructure C} {R : ExtraArrows C} {w : AbsoluteValue k ℝ≥0}

namespace Expansion
variable {A B D E Z : Shape C}

theorem left (A : Shape C) {f} (h : Expansion p R w B D f) :
    Expansion p R w (.prod A B) (.prod A D) (A.eval ◁ f) := by
  simpa only [id_tensorHom] using (id A).tensor h

theorem right {f} (h : Expansion p R w A B f) (D : Shape C) :
    Expansion p R w (.prod A D) (.prod B D) (f ▷ D.eval) := by
  simpa only [tensorHom_id] using h.tensor (id D)

theorem join {f g} (h : Expansion p R w A (.prod B Z) f)
    (h' : Expansion p R w (.prod Z D) E g) :
    Expansion p R w (.prod A D) (.prod B E) (glue f g) :=
  (h.tensor (id D)).comp ((move (.assoc B Z D)).comp ((id B).tensor h'))

theorem trace {f} (h : Expansion p R w (.prod A Z) (.prod B Z) f) :
    Expansion p R w A B (closeRight p f) :=
  (move (.symm (.right A))).comp ((left A (pure (.cup Z))).comp
    ((move (.symm (.assoc A Z Z.dual))).comp ((h.right Z.dual).comp
      ((move (.assoc B Z Z.dual)).comp ((left B (pure (.close Z))).comp
        (move (.right B)))))))

variable [IsAlgClosed k] [Fintype (SimpleClass C)]
    (r : RibbonStructure C)

theorem meridian (hw : IsNonarchimedean w) (A : Shape C) :
    Expansion r.toBraidingTwist.toPivotal R w A A
      (weightedEncircling k r (ribbonSimpleDimensionOver k r) A.eval) := by
  apply sum hw
  intro i
  apply scale (integral_le hw (pivotalDimension_isIntegral k r.toBraidingTwist.toPivotal i.rep))
  exact trace ((move (.braid A (.strand i.rep))).comp (move (.braid (.strand i.rep) A)))

end Expansion

namespace Bundle
variable {T : Type} [Fintype T]

structure Resolved (p : PivotalStructure C) (R : ExtraArrows C)
    (w : AbsoluteValue k ℝ≥0) (δ : k) (a : Bundle C T) : Prop where
  total : ∀ f : 𝟙_ C ⟶ a.obj, f ≫ (∑ i, a.row i ≫ a.col i) = f
  projector : Expansion p R w a.tag a.tag (δ • ∑ i, a.row i ≫ a.col i)

variable (A B : Shape C) (b : Module.Basis T k (A.eval ⟶ B.eval))
    (g : T → (B.eval ⟶ A.eval))

def rect (p : PivotalStructure C) : Bundle C T :=
  ⟨.prod B A.dual,fun i => bent (b i),fun i => bentRow p (g i)⟩

variable [IsAlgClosed k] [Fintype (SimpleClass C)] (r : RibbonStructure C)

theorem resolved_rect (hw : IsNonarchimedean w) (hm : r.IsModular k)
    (dual : ∀ f i, comparisonTrace k p.iso A.eval (f ≫ g i) = b.repr f i) :
    Resolved r.toBraidingTwist.toPivotal R w
      (∑ i : SimpleClass C, ribbonSimpleDimensionOver k r i ^ 2) (rect A B b g p) := by
  refine ⟨inverseTrace_tree k p b g dual,?_⟩
  dsimp only [rect]
  rw [inverseTrace_meridian k p r hm b g dual]
  exact Expansion.meridian r hw _

end Bundle
end CatLib.Frobenius.Contraction
