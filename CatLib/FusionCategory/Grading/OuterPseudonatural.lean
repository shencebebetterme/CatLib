/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 10:02:33 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.IntertwiningComposite
public import CatLib.FusionCategory.Grading.OuterMonoidal

/-! # The pseudonatural equivalence comparing two line translations -/

@[expose] public section
noncomputable section
namespace CatLib.FusionGrading
open CategoryTheory MonoidalCategory Limits
open scoped Classical
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]
    [Fintype (SimpleClass C)] {G : Type u} [Group G] (γ : FusionGrading k C G)
attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance] neutralFusionCategory
set_option maxHeartbeats 300000
local notation "D" => γ.Component 1
variable {γ}
namespace Frame
variable (P : γ.Frame)
local notation "J" => γ.homogeneousInclusion
local notation "I" => ObjectProperty.ι (γ.component k C 1)

open Category FactorTrees
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open FactorTransport
variable (g h : G)

theorem chi_along (V : D) :
    Along (across ((I).mapIso (P.chi g h V)) (P.move (g*h) V))
      (across (P.move g ((P.twist h).obj V)) (P.move h V)) (P.factorIso g h) :=
  Along.from_factor _ _ _ _ (P.chi_spec g h V)

theorem chi_natural {V W : D} (f : V ⟶ W) :
    ((P.twist g).map ((P.twist h).map f)) ▷ P.factor g h ≫ (P.chi g h W).hom =
      (P.chi g h V).hom ≫ P.factor g h ◁ (P.twist (g*h)).map f := by
  let := (P.inv (g*h)).isEquivalence_tensorRight
  have e := (P.chi_along g h V).transport (P.chi_along g h W)
    ((P.move_square g ((P.twist h).map f)).through (P.move_square h f))
  apply (γ.component k C 1).hom_ext
  exact (Intertwines.through_iff (P.move_square (g*h) f)).mp e

theorem chi_tensor (V W : D) :
    ((P.twist g).map (P.psi h V W).hom ≫
      (P.psi g ((P.twist h).obj V) ((P.twist h).obj W)).hom) ▷ P.factor g h ≫
      (stack (P.chi g h V) (P.chi g h W)).hom =
    (P.chi g h (V ⊗ W)).hom ≫ P.factor g h ◁ (P.psi (g*h) V W).hom := by
  let := (P.inv (g*h)).isEquivalence_tensorRight
  have sq := (P.move_square g (P.psi h V W).hom).comp
    (P.psi_square g ((P.twist h).obj V) ((P.twist h).obj W))
  rw [comp_id] at sq
  have j := sq.through (P.psi_square h V W)
  rw [Intertwines.stack_across] at j
  have e := (P.chi_along g h (V ⊗ W)).transport
    ((P.chi_along g h V).tensor (P.chi_along g h W)) j
  rw [← Intertwines.stack_across] at e
  apply (γ.component k C 1).hom_ext
  exact (Intertwines.through_iff (P.psi_square (g*h) V W)).mp e

theorem chi_unit :
    ((P.twist g).map (P.psiUnit h).hom ≫ (P.psiUnit g).hom) ▷ P.factor g h ≫
      (Intertwines.unit (P.factor g h)).hom =
    (P.chi g h (𝟙_ D)).hom ≫ P.factor g h ◁ (P.psiUnit (g*h)).hom := by
  let := (P.inv (g*h)).isEquivalence_tensorRight
  have sq := (P.move_square g (P.psiUnit h).hom).comp (P.psiUnit_square g)
  rw [comp_id] at sq
  have e := (P.chi_along g h (𝟙_ D)).transport (Along.unit (P.factorIso g h))
    (sq.through (P.psiUnit_square h))
  apply (γ.component k C 1).hom_ext
  exact (Intertwines.through_iff (P.psiUnit_square (g*h))).mp e

end Frame

end CatLib.FusionGrading
