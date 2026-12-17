/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 13:36:13 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.DoubleBraided

/-! # The associator of right DPR modules

In the right-module convention the rebracketing map acts by Φ⁻¹,
hence by the scalar ω(a,b,c) on the three indicated fluxes.
-/

@[expose] public section
noncomputable section
namespace CatLib.TwistedDouble
open CategoryTheory MonoidalCategory GradedVec
universe u
variable {k G : Type u} [Field k] [Group G] [Fintype G] {ω : G → G → G → kˣ}
  {h : IsAssociatorCocycle ω} {n : IsNormalizedAssociator ω} (M N P : Rep h n)
local notation "μ" => moduleRepresentation h n
local notation "Z" => centerFunctor (h := h) (n := n)
attribute [local instance] diagramConvolution diagramConvolutionLinear diagramConvolutionPreadditive

omit [Fintype G] in
private theorem rebracket (D E J L R : Discrete G ⥤ ModuleCat.{u} k)
    (i : L ⟶ D ⊗ E) (o : E ⊗ J ⟶ R) {a b c : G} (v : D.obj ⟨a⟩)
    (w : E.obj ⟨b⟩) (u : J.obj ⟨c⟩) (vw : L.obj ⟨a*b⟩) (wu : R.obj ⟨b*c⟩)
    (hi : i.app ⟨a*b⟩ vw = pureTensor D E rfl v w)
    (ho : o.app ⟨b*c⟩ (pureTensor E J rfl w u) = wu) :
    (D ◁ o).app ⟨a*b*c⟩ ((twistAssociator ω D E J).hom.app _
      ((i ▷ J).app _ (pureTensor L J rfl vw u))) =
    (ω a b c : k) • pureTensor D R (mul_assoc a b c).symm v wu := by
  simp only [whiskerRight_pureTensor,hi,twistAssociator_hom_pureTensor,map_smul,
    whiskerLeft_pureTensor,ho]

/-- On the inverse comparison, the summand M_a ⊗ N_b embeds by the canonical tensor vector. -/
theorem recoveryIso_inv_tensor {a b g : G} (p : a*b=g) (v : flux (μ M) a) (w : flux (μ N) b) :
    (recoveryIso n ((Z).obj M ⊗ (Z).obj N)).inv.f.hom.app ⟨g⟩
      (pureTensor (fluxDiagram (μ M)) (fluxDiagram (μ N)) p v w) = tensorVector M N p v w := by
  let e := recoveryIso n ((Z).obj M ⊗ (Z).obj N)
  apply (tensorFlux M N g).injective
  rw [tensorVector,LinearEquiv.apply_symm_apply]
  exact congrArg (fun f => f.f.hom.app ⟨g⟩
    (pureTensor (fluxDiagram (μ M)) (fluxDiagram (μ N)) p v w)) e.inv_hom_id

/-- The actual associator (M ⊗ N) ⊗ P ≅ M ⊗ (N ⊗ P) has eigenvalue ω(a,b,c)
after identifying the two bracketings of each homogeneous summand. -/
theorem associator_tensorVector {a b c : G} (v : flux (μ M) a) (w : flux (μ N) b) (u : flux (μ P) c) :
    mapFlux (h := h) (n := n) (α_ M N P).hom (a*b*c)
        (tensorVector (M ⊗ N) P rfl (tensorVector M N rfl v w) u) =
      (ω a b c : k) • tensorVector M (N ⊗ P) (mul_assoc a b c).symm v (tensorVector N P rfl w u) := by
  let X := (Z).obj M
  let Y := (Z).obj N
  let U := (Z).obj P
  let A := recoveryIso n (X ⊗ Y)
  let B := recoveryIso n (Y ⊗ U)
  let f := (A.hom ▷ U) ≫ (α_ X Y U).hom ≫ (X ◁ B.inv)
  apply (tensorFlux M (N ⊗ P) (a*b*c)).injective
  rw [map_smul]
  refine (recoveredFlux_map n f (a*b*c) _).trans ?_
  let d := fluxDiagram (μ M)
  let e := fluxDiagram (μ N)
  let j := fluxDiagram (μ P)
  let l := fluxDiagram (μ (asRightModule (M ⊗ N)))
  let r := fluxDiagram (μ (asRightModule (N ⊗ P)))
  let i : l ⟶ d ⊗ e := A.hom.f.hom
  let o : e ⊗ j ⟶ r := B.inv.f.hom
  have hi : i.app ⟨a*b⟩ (tensorVector M N rfl v w) = pureTensor d e rfl v w :=
    (tensorFlux M N (a*b)).apply_symm_apply _
  have ho : o.app ⟨b*c⟩ (pureTensor e j rfl w u) = tensorVector N P rfl w u :=
    recoveryIso_inv_tensor N P rfl w u
  change (d ◁ o).app ⟨a*b*c⟩ ((twistAssociator ω d e j).hom.app _
    ((i ▷ j).app _ (tensorFlux (M ⊗ N) P (a*b*c) (tensorVector (M ⊗ N) P rfl
      (tensorVector M N rfl v w) u)))) = _
  have ev (S T : Rep h n) {s t g : G} (p : s*t=g) (v : flux (μ S) s) (w : flux (μ T) t) :
      tensorFlux S T g (tensorVector S T p v w) =
        pureTensor (fluxDiagram (μ S)) (fluxDiagram (μ T)) p v w :=
    (tensorFlux S T g).apply_symm_apply _
  simp only [ev]
  exact rebracket (ω := ω) d e j l r i o v w u _ _ hi ho

end CatLib.TwistedDouble
