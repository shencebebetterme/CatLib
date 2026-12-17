/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:27:15 +08:00
-/
module

public import papers.P20261216_Shen_PivotalHeight.Impl.Blocks
public import CatLib.FusionCategory.Witt.GluingDiagonal
public import CatLib.FusionCategory.Witt.ProductRibbon

/-! # Gluing along a braid-reversing equivalence, equation (10.1)

The Lagrangian algebra, its block isomorphism and the ambient product
ribbon are constructed from the two local extensions. The left branch
corresponding to a right label is the carrier of the transported dual.
-/

@[expose] public section
noncomputable section
namespace CatLib.PivotalHeight.Blocks
open CategoryTheory MonoidalCategory Limits Witt.Product
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {X M D : Witt.Model ℂ} {I : Type} [Fintype I]
    (p : Witt.Product X M D)
    (trivial : ∀ V : X.C, IsTensorInvertible V → Nonempty (V ≅ 𝟙_ X.C))
    (A : X.C) [MonObj A] (hA : IsConnectedEtaleAlgebraObject ℂ A)
    (R : M.C) [MonObj R] (hR : IsConnectedEtaleAlgebraObject ℂ R)
    (a : I ≃ SimpleClass (LocalModules R)) (E : LocalDualEquivalence A hA R hR)
    (r : RibbonStructure X.C) (s : RibbonStructure M.C)

omit [Fintype I] in
theorem dualPartner_simple (i : I) : Simple (dualPartner A hA R hR a E i) := by
  let := LocalModules.braidedFusion ℂ R hR
  let := LocalModules.braidedFusion ℂ A hA
  let V := (fusionDualClass ℂ (a i)).rep
  let := reverseBraiding (LocalModules R)
  exact simple_obj E.equiv.functor V

omit [Fintype I] in
theorem dualPartner_nonzero (i : I) : ¬ IsZero (dualPartner A hA R hR a E i).obj.A := by
  let V := dualPartner A hA R hR a E i
  let : Simple V := dualPartner_simple A hA R hR a E i
  intro h
  apply id_nonzero V
  apply (LocalModules.forget A).map_injective
  exact h.eq_of_src _ _

/-- Use the diagonal construction, indexed by the simple right local modules. -/
def ofGluing : Blocks a :=
  let g := p.glue A hA R hR a E
  { X := X
    trivial := trivial
    D := D
    prod := p
    r := p.ribbon r s
    H := fun i => (dualPartner A hA R hR a E i).obj.A
    nz := dualPartner_nonzero A hA R hR a E
    A := g.choose.X
    mon := g.choose.mon
    lag := g.choose_spec.1
    dec := g.choose_spec.2.some }

/-- A block's twist is the product of the two original carrier twists,
even when their product is nontrivial. -/
theorem ofGluing_twist (i : I) {x y : ℂ}
    (l : r.θ.hom.app (dualPartner A hA R hR a E i).obj.A =
      x • 𝟙 (dualPartner A hA R hR a E i).obj.A)
    (t : s.θ.hom.app (branch a i) = y • 𝟙 (branch a i)) :
    let B := ofGluing p trivial A hA R hR a E r s
    B.r.θ.hom.app (B.prod.F.obj (B.H i) ⊗ B.prod.G.obj (branch a i)) =
      (x * y) • 𝟙 (B.prod.F.obj (B.H i) ⊗ B.prod.G.obj (branch a i)) :=
  p.ribbon_pair_scalar r s l t

end CatLib.PivotalHeight.Blocks
