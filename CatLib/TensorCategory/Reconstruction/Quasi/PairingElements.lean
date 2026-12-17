/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 20:45:03 +08:00
-/
module

public import CatLib.TensorCategory.Reconstruction.Quasi.Pairing

/-! # Comparing a quasi-fiber cup and cap with an exact pairing (EGNO §5.13)

A perfect pairing identifies a cap with an endomorphism of the first
factor, and similarly for a cup. Dinaturality makes these endomorphisms
into the two elements α and β of the algebra of natural endomorphisms.
-/

@[expose] public section
noncomputable section
namespace CatLib.FiberEnd
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

section Pairings

variable {D : Type*} [Category* D] [MonoidalCategory D] {U V W Z : D}
    (p : ExactPairing U W)

/-- A pair of maps adjoint for the caps is also adjoint for the cups. -/
theorem coevaluation_of_evaluation (q : ExactPairing V Z) (f : U ⟶ V) (g : Z ⟶ W)
    (h : g ▷ U ≫ p.evaluation' = Z ◁ f ≫ q.evaluation') :
    q.coevaluation' ≫ V ◁ g = p.coevaluation' ≫ f ▷ W := by
  let : HasLeftDual W := { leftDual := U, exact := p }
  let : HasLeftDual Z := { leftDual := V, exact := q }
  have hf : f = (ᘁg : U ⟶ V) := by
    apply eq_of_evaluation q
    exact h.symm.trans (leftAdjointMate_comp_evaluation g).symm
  rw [hf]
  exact (coevaluation_comp_leftAdjointMate g).symm

/-- The unique endomorphism of the first factor giving the specified cap. -/
def ofCap (c : W ⊗ U ⟶ 𝟙_ D) : U ⟶ U :=
  tensorLeftHomEquiv U U W (𝟙_ D) c ≫ (ρ_ U).hom

theorem ofCap_evaluation (c : W ⊗ U ⟶ 𝟙_ D) :
    W ◁ ofCap p c ≫ p.evaluation' = c := by
  let : HasLeftDual W := { leftDual := U, exact := p }
  apply (tensorLeftHomEquiv U (ᘁW) W (𝟙_ D)).injective
  refine (tensorLeftHomEquiv_whiskerLeft_comp_evaluation (Z := W) (ofCap p c)).trans ?_
  unfold ofCap
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rfl

/-- The unique endomorphism of the first factor giving the specified cup. -/
def ofCup (c : 𝟙_ D ⟶ U ⊗ W) : U ⟶ U :=
  (λ_ U).inv ≫ (tensorRightHomEquiv (𝟙_ D) U W U).symm c

theorem ofCup_coevaluation (c : 𝟙_ D ⟶ U ⊗ W) :
    p.coevaluation' ≫ ofCup p c ▷ W = c := by
  apply (tensorRightHomEquiv (𝟙_ D) U W U).symm.injective
  refine (tensorRightHomEquiv_symm_coevaluation_comp_whiskerRight (Y' := W) (ofCup p c)).trans ?_
  unfold ofCup
  rw [Iso.hom_inv_id_assoc]

end Pairings

universe w
variable (k : Type w) [Field k] {C : Type*} [Category* C] [MonoidalCategory C]
    [Abelian C] [Linear k C] [RightRigidCategory C]
    (F : C ⥤ ModuleCat.{w} k) (J : QuasiFiberStructure k F)
    (p : ∀ X : C, ExactPairing (F.obj X) (F.obj (Xᘁ)))
    (hp : ∀ {X Y : C} (f : X ⟶ Y), F.map (fᘁ) ▷ F.obj X ≫ (p X).evaluation' =
      F.obj (Yᘁ) ◁ F.map f ≫ (p Y).evaluation')

/-- The element α of §5.13, obtained by transposing the transported evaluation. -/
def quasiAlpha : End F := End.of {
  app := fun X => ofCap (p X) (quasiEvaluation k F J X)
  naturality := by
    intro X Y f
    apply eq_of_evaluation (p Y)
    rw [whiskerLeft_comp, Category.assoc, ofCap_evaluation, ← quasiEvaluation_naturality,
      whiskerLeft_comp, Category.assoc, ← hp f, whisker_exchange_assoc, ofCap_evaluation] }

/-- The element β of §5.13, obtained by transposing the transported coevaluation. -/
def quasiBeta : End F := End.of {
  app := fun X => ofCup (p X) (quasiCoevaluation k F J X)
  naturality := by
    intro X Y f
    apply eq_of_coevaluation (p X)
    have hc := coevaluation_of_evaluation (p X) (p Y) (F.map f) (F.map (fᘁ)) (hp f)
    rw [comp_whiskerRight, ← Category.assoc, ← hc, Category.assoc, whisker_exchange,
      ← Category.assoc, ofCup_coevaluation, quasiCoevaluation_naturality,
      comp_whiskerRight, ← Category.assoc, ofCup_coevaluation] }

@[reassoc] theorem quasiAlpha_evaluation (X : C) :
    F.obj (Xᘁ) ◁ (quasiAlpha k F J p hp).asHom.app X ≫ (p X).evaluation' =
      quasiEvaluation k F J X :=
  ofCap_evaluation (p X) _

@[reassoc] theorem quasiBeta_coevaluation (X : C) :
    (p X).coevaluation' ≫ (quasiBeta k F J p hp).asHom.app X ▷ F.obj (Xᘁ) =
      quasiCoevaluation k F J X :=
  ofCup_coevaluation (p X) _

variable (S : End F →ₐ[k] (End F)ᵐᵒᵖ)
    (hS : ∀ (a : End F) (X : C), F.obj (Xᘁ) ◁ (MulOpposite.unop (S a)).asHom.app X ≫
      (p X).evaluation' = a.asHom.app (Xᘁ) ▷ F.obj X ≫ (p X).evaluation')

include hS in
omit [Abelian C] [Linear k C] in
@[reassoc] theorem quasiS_coevaluation (a : End F) (X : C) :
    (p X).coevaluation' ≫ (MulOpposite.unop (S a)).asHom.app X ▷ F.obj (Xᘁ) =
      (p X).coevaluation' ≫ F.obj X ◁ a.asHom.app (Xᘁ) :=
  (coevaluation_of_evaluation (p X) (p X) _ _ (hS a X).symm).symm

end CatLib.FiberEnd
