/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:25:51 +08:00
-/
module

public import CatLib.FusionCategory.Morita.BrauerPicardPrism
public import CatLib.FusionCategory.Grading.ProductScalar
public import CatLib.FusionCategory.Grading.ProductMarked
public import CatLib.FusionCategory.Grading.DiagramTwist
public import CatLib.FusionCategory.Grading.DiagramProductIso
public import CatLib.AlgebraicTopology.CategoricalGroup.Vertical

@[expose] public section

/-!
# Reading off the ends of a Brauer–Picard cylinder

Trivializing the vertical arrows compares the cylinder to its bottom
face. Pulling the cylinder back to this fixed frame leaves a scalar
three-cocycle. Its two restrictions agree in cohomology, which yields
an equivalence of the marked extensions at the ends.
-/

noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory BrauerPicard CategoricalGroup
open scoped CategoryTheory.Prod
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 4096
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G]
  {B : Type (u+1)} [Category.{u} B] [FusionCategory k B]

local notation "𝒥" => SingleObj Gᵐᵒᵖ
local notation "𝒟" => BrauerPicard.pentagon k B
local notation "f₀" => Prod.sectL 𝒥 (0 : Fin 2)
local notation "f₁" => Prod.sectL 𝒥 (1 : Fin 2)
local notation "π₁" => CategoryTheory.Prod.fst 𝒥 (Fin 2)

open PicardMultiplication
namespace BrauerPicard.Comparison

/-- Comparing each arrow with its projection to the bottom. -/
def contract {I : Type*} [Category* I] {x : (𝒟).Diagram I}
    {y : (𝒟).Diagram (I × Fin 2)}
    (h : y.comap (Prod.sectL I 0) = x)
    (v : ∀ i, y.obj ((Prod.interval I).app i) ≅ 𝟙_ (BrauerPicard k B)) :
    Comparison (x.comap (CategoryTheory.Prod.fst I (Fin 2))).toDiagramFrame y := by
  subst x
  exact ofNatTrans y (Prod.fromBottom I) (y.fromBottomIso v)

variable {P Q : PicardMultiplication k G B} (a : P.CoherentReassociation) (b : Q.CoherentReassociation)

theorem exists_productIso {y : (𝒟).Diagram 𝒥}
    (z : Comparison a.diagram.toDiagramFrame y) (hy : y = b.diagram) :
    ∃ j : P.ProductIso Q, z.pull = (j.pullCoherent b).diagram := by
  subst y
  obtain ⟨j,rfl⟩ := ProductIso.diagramComparison_surjective a b z
  exact ⟨j,j.diagramComparison_pull a b⟩

/-- Pullbacks through the two edge comparisons agree up to a scalar tensorator. -/
theorem classOf_eq_of_cylinder {y : (𝒟).Diagram (𝒥 × Fin 2)}
    (h₀ : y.comap f₀ = a.diagram) (h₁ : y.comap f₁ = b.diagram)
    (v : ∀ i, y.obj ((Prod.interval 𝒥).app i) ≅ 𝟙_ (BrauerPicard k B)) :
    ∃ (j : P.ProductIso P) (l : P.ProductIso Q),
      CoherentReassociation.classOf (j.pullCoherent a) =
        CoherentReassociation.classOf (l.pullCoherent b) := by
  let z := contract h₀ v
  obtain ⟨ω,h⟩ := Pentagon.Diagram.exists_difference
    (x := a.diagram.comap π₁) (y := z.pull) rfl
  obtain ⟨j,hj⟩ := exists_productIso a a (z.comap f₀) h₀
  obtain ⟨l,hl⟩ := exists_productIso a b (z.comap f₁) h₁
  exact ⟨j,l,CoherentReassociation.classOf_eq_of_prism a (j.pullCoherent a) (l.pullCoherent b)
    (z := ω) h (Prod.interval 𝒥) rfl rfl hj hl⟩

end BrauerPicard.Comparison

namespace FusionGrading.FixedExtension
variable [Finite G] (X Y : FixedExtension k G B)

omit [CharZero k] in
private theorem realizeEq {P Q : PicardMultiplication k G B}
    (a : P.CoherentReassociation) (b : Q.CoherentReassociation)
    (j : P.ProductIso Q) (h : j.Intertwines a.val b.val) :
    (realize (⟨P.classOf, P, rfl, a⟩ : FixedExtension k G B)).classOf =
    (realize (⟨Q.classOf, Q, rfl, b⟩ : FixedExtension k G B)).classOf :=
  (realize_eq_iff (k := k) (G := G) (B := B) ⟨P.classOf,P,rfl,a⟩ ⟨Q.classOf,Q,rfl,b⟩).mpr
    (equivalent_of_productIso _ _ j h)

theorem equivalent_of_cylinder {y : (𝒟).Diagram (𝒥 × Fin 2)}
    (h₀ : y.comap f₀ = X.diagram.val) (h₁ : y.comap f₁ = Y.diagram.val)
    (v : ∀ i, y.obj ((Prod.interval 𝒥).app i) ≅ 𝟙_ (BrauerPicard k B)) :
    X.Equivalent Y := by
  apply (realize_eq_iff X Y).mp
  rcases X with ⟨_,P,rfl,a⟩
  rcases Y with ⟨_,Q,rfl,b⟩
  obtain ⟨j,l,e⟩ := BrauerPicard.Comparison.classOf_eq_of_cylinder a b h₀ h₁ v
  obtain ⟨f,w⟩ := CoherentReassociation.exists_productIso_of_classOf_eq _ _ e
  exact (realizeEq (j.pullCoherent a) a j (j.intertwines_pull a.val)).symm.trans
    ((realizeEq (j.pullCoherent a) (l.pullCoherent b) f w).trans
      (realizeEq (l.pullCoherent b) b l (l.intertwines_pull b.val)))
end FusionGrading.FixedExtension
end CatLib
