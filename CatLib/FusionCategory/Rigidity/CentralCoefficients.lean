/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:18:36 +08:00
-/
module

public import CatLib.FusionCategory.Rigidity.CoefficientEnd

/-! # Central maps and their coefficients

For a central coefficient `Q` with right dual, the coinduced unit `A`
represents the maps `U(P) ⟶ U(Q)` by central maps `P ⟶ Q ⊗ A`.
The representing equivalence is given by applying the projection on `A`.
This is the adjunction used at each step of the relative cobar resolution.

See Faitg, Gainutdinov and Schweigert, *Davydov–Yetter cohomology and
relative homological algebra*, §4.
-/

@[expose] public section
noncomputable section

namespace CatLib
open CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

namespace RelativeCenter

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C]
  [MonoidalCategory D] {F : C ⥤ D} [F.Monoidal]

/-- The strict forgetful functor `U : Z(F) ⥤ D` takes a cup and cap
to their underlying maps. In particular, forming mates commutes with `U`. -/
@[instance_reducible] def underlyingPairing (Q T : RelativeCenter F) [ExactPairing Q T] :
    ExactPairing Q.1 T.1 where
  coevaluation' := (η_ Q T).f
  evaluation' := (ε_ Q T).f
  coevaluation_evaluation' :=
    congrArg (fun f => f.f) (ExactPairing.coevaluation_evaluation Q T)
  evaluation_coevaluation' :=
    congrArg (fun f => f.f) (ExactPairing.evaluation_coevaluation Q T)

/-- Frobenius reciprocity extends the universal property of `p : U(A) ⟶ 𝟙`
to `U(Q) ◁ p` for every right-dualizable central object `Q`. -/
theorem projection_bijective {A : RelativeCenter F} (p : A.1 ⟶ 𝟙_ D)
    (h : ∀ X : RelativeCenter F, Function.Bijective (fun f : X ⟶ A => f.f ≫ p))
    (P Q : RelativeCenter F) [HasRightDual Q] :
    Function.Bijective (fun f : P ⟶ Q ⊗ A => f.f ≫ Q.1 ◁ p ≫ (ρ_ Q.1).hom) := by
  let := underlyingPairing Q (Qᘁ)
  let e := (tensorLeftHomEquiv P Q (Qᘁ) A).symm.trans <|
    (Equiv.ofBijective _ (h ((Qᘁ) ⊗ P))).trans <|
      (tensorLeftHomEquiv P.1 Q.1 (Qᘁ).1 (𝟙_ D)).trans
        ((Iso.refl P.1).homCongr (ρ_ Q.1))
  suffices (fun f : P ⟶ Q ⊗ A => f.f ≫ Q.1 ◁ p ≫ (ρ_ Q.1).hom) = e by
    rw [this]
    exact e.bijective
  funext f
  change _ = 𝟙 P.1 ≫ tensorLeftHomEquiv P.1 Q.1 (Qᘁ).1 (𝟙_ D)
    ((tensorLeftHomEquiv P.1 Q.1 (Qᘁ).1 A.1).symm f.f ≫ p) ≫ (ρ_ Q.1).hom
  rw [Category.id_comp, tensorLeftHomEquiv_naturality, Equiv.apply_symm_apply, Category.assoc]

end RelativeCenter

namespace DavydovYetter
variable (k : Type*) [Field k] [IsAlgClosed k] {C D : Type*} [Category* C] [Category* D]
  [FusionCategory k C] [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal]
  [Preadditive D] [MonoidalPreadditive D] [Linear k D] [MonoidalLinear k D]
  [F.Additive] [F.Linear k] [∀ X Y : D, Module.Finite k (X ⟶ Y)]

omit [MonoidalPreadditive D] [MonoidalLinear k D] in
/-- The coinduction bijection at `𝟙` forgets the crossing and applies the projection. -/
theorem coinducedUnitEquiv_apply {P : RelativeCenter F} (f : P ⟶ coinducedUnit k F) :
    coinducedUnitEquiv k F P f = f.f ≫ projection k F := by
  simp only [coinducedUnitEquiv, Equiv.trans_apply,
    Iso.homCongr_apply, Iso.refl_inv, Category.id_comp, Iso.symm_hom, projection]
  erw [RelativeCenter.inductionHomEquiv_apply, Category.assoc]

/-- The coefficient adjunction `Hom_{Z(F)}(P,Q ⊗ A) ≃ₗ[k] Hom_D(U(P),U(Q))`. -/
def centralCoefficientEquiv (P Q : RelativeCenter F) [HasRightDual Q] :
    (P ⟶ (step k F).obj Q) ≃ₗ[k] (P.1 ⟶ Q.1) :=
  LinearEquiv.ofBijective
    ((Linear.rightComp k P.1 (Q.1 ◁ projection k F ≫ (ρ_ Q.1).hom)).comp
      ((RelativeCenter.forget F).mapLinearMap k (X := P) (Y := (step k F).obj Q)))
    (RelativeCenter.projection_bijective (projection k F) (fun X => by
      simp_rw [← coinducedUnitEquiv_apply]
      exact (coinducedUnitEquiv k F X).bijective) P Q)

/-- On a central arrow `f`, the last factor is removed with `Q ◁ p`. -/
theorem centralCoefficientEquiv_apply {P Q : RelativeCenter F} [HasRightDual Q]
    (f : P ⟶ (step k F).obj Q) :
    centralCoefficientEquiv k F P Q f = f.f ≫ Q.1 ◁ projection k F ≫ (ρ_ Q.1).hom := rfl

/-- The adjunction respects precomposition by maps of central parameters. -/
theorem centralCoefficientEquiv_naturality_left {P P' Q : RelativeCenter F} [HasRightDual Q]
    (g : P' ⟶ P) (f : P ⟶ (step k F).obj Q) :
    centralCoefficientEquiv k F P' Q (g ≫ f) =
      g.f ≫ centralCoefficientEquiv k F P Q f :=
  Category.assoc g.f f.f (Q.1 ◁ projection k F ≫ (ρ_ Q.1).hom)

/-- A change of coefficients `Q ⟶ Q'` acts by ordinary postcomposition. -/
theorem centralCoefficientEquiv_naturality_right {P Q Q' : RelativeCenter F}
    [HasRightDual Q] [HasRightDual Q'] (f : P ⟶ (step k F).obj Q) (g : Q ⟶ Q') :
    centralCoefficientEquiv k F P Q' (f ≫ (step k F).map g) =
      centralCoefficientEquiv k F P Q f ≫ g.f := by
  change (f.f ≫ g.f ▷ (coinducedUnit k F).1) ≫ Q'.1 ◁ projection k F ≫ (ρ_ Q'.1).hom =
    (f.f ≫ Q.1 ◁ projection k F ≫ (ρ_ Q.1).hom) ≫ g.f
  simp only [Category.assoc, ← whisker_exchange_assoc, rightUnitor_naturality]

end DavydovYetter
end CatLib
