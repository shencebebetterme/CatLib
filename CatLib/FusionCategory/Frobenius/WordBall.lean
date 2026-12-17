/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 06:59:41 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.TensorPartner
public import CatLib.FusionCategory.Frobenius.VacuumArrows

/-! # Unit-ball calculus for the graded word lattice -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.BraidCoordinates
open CategoryTheory MonoidalCategory FusionCenter FusionMultiplicity FusionMultiplicity.Rules FusionTree
open scoped NNReal Classical
attribute [local instance] RigidForm.fusion RigidForm.rigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} {P : N.RigidForm ℂ} [BraidedCategory P.Space] {cup cap : I → ℂˣ}
    {d : FusionTree I × FusionTree I → ℕ} {l : Lattice ℂ P.line d}
    {p : PivotalStructure P.Space} {δ : ℂ} {w : AbsoluteValue ℂ ℝ≥0}
    (h : WordLattice p δ (moves P cup cap) w l)

def SmallMap (_ : WordLattice p δ (moves P cup cap) w l) (i j : FusionTree I)
    (f : i.obj P.line ⟶ j.obj P.line) := l.sizes w i j f ≤ 1

namespace SmallMap
variable {i j t : FusionTree I}

theorem comp {f : i.obj P.line ⟶ j.obj P.line} {g : j.obj P.line ⟶ t.obj P.line}
    (hf : SmallMap h i j f) (hg : SmallMap h j t g) : SmallMap h i t (f ≫ g) :=
  (h.comp i j t f g).trans (mul_le_one' hf hg)

theorem wl (u : FusionTree I) {f : i.obj P.line ⟶ j.obj P.line} (hf : SmallMap h i j f) :
    SmallMap h (node u i) (node u j) (u.obj P.line ◁ f) := by
  rw [← id_tensorHom]
  exact (h.tensor u u i j _ _).trans (mul_le_one' (h.id u) hf)

theorem wr {f : i.obj P.line ⟶ j.obj P.line} (hf : SmallMap h i j f) (u : FusionTree I) :
    SmallMap h (node i u) (node j u) (f ▷ u.obj P.line) := by
  rw [← MonoidalCategory.tensorHom_id]
  exact (h.tensor i j u u _ _).trans (mul_le_one' hf (h.id u))

theorem assoc (a b c : FusionTree I) :
    SmallMap h (node (node a b) c) (node a (node b c))
      (α_ (a.obj P.line) (b.obj P.line) (c.obj P.line)).hom :=
  h.fixed (.assoc a b c)

theorem assocInv (a b c : FusionTree I) :
    SmallMap h (node a (node b c)) (node (node a b) c)
      (α_ (a.obj P.line) (b.obj P.line) (c.obj P.line)).inv :=
  h.fixed (.assocInv a b c)

theorem left (a : FusionTree I) :
    SmallMap h (node (leaf N.unit) a) a (λ_ (a.obj P.line)).hom := h.fixed (.left a)

theorem rightInv (a : FusionTree I) :
    SmallMap h a (node a (leaf N.unit)) (ρ_ (a.obj P.line)).inv := h.fixed (.rightInv a)

end SmallMap
end CatLib.Frobenius.BraidCoordinates
