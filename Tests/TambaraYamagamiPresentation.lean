/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:42:55 +08:00
-/
import CatLib.Models.TambaraYamagami.Presentation
import CatLib.Models.TambaraYamagami.Realization

/-! Recover the graded presentation of an actual Tambara–Yamagami category
from its tensor multiplicities alone, over the original splitting field. -/

noncomputable section

open CategoryTheory MonoidalCategory
open CatLib CatLib.TambaraYamagami

namespace Tests.TambaraYamagamiPresentation

variable {A k : Type} [AddCommGroup A] [DecidableEq A] [Fintype A] [Field k]
    (χ : A → A → kˣ) (τ : k) [IsParameterPair χ τ]

local notation "T" => TambaraYamagami.Category χ τ

theorem table (a b c : Label A) :
    fusionMultiplicity k ((simpleEquiv χ τ) a).rep ((simpleEquiv χ τ) b).rep
      ((simpleEquiv χ τ) c).rep = fusion a b c :=
  (fusionMultiplicity_congr k (SimpleClass.repOfIso (line χ τ a))
    (SimpleClass.repOfIso (line χ τ b)) (SimpleClass.repOfIso (line χ τ c))).trans
    (line_multiplicity χ τ a b c)

example : simpleEquiv χ τ (.grp 0) = fusionUnitClass (C := T) k :=
  unit_eq_of_fusion k (simpleEquiv χ τ) (table χ τ)

def recovered : (rules A).Presentation k T :=
  presentationOfFusion k (simpleEquiv χ τ) (GradedVec.isSplit k (Label A)) (table χ τ)

example (a : Label A) :
    (recovered χ τ).equivalence.functor.obj (GradedVec.line k a) ≅ line χ τ a :=
  presentationOfFusionLineIso k (simpleEquiv χ τ) (GradedVec.isSplit k (Label A)) (table χ τ) a ≪≫
    SimpleClass.repOfIso (line χ τ a)

example :
    letI := (recovered χ τ).monoidalCategory
    (recovered χ τ).equivalence.functor.Monoidal :=
  (recovered χ τ).monoidalFunctor

example {X X' Y Y' : GradedVec k (Label A)} (f : X ⟶ X') (g : Y ⟶ Y') :
    let P := recovered χ τ
    let F := P.equivalence.functor
    (F.map f ⊗ₘ F.map g) ≫ (P.tensorIso X' Y').hom =
      (P.tensorIso X Y).hom ≫ F.map ((rules A).tensorHom f g) :=
  (recovered χ τ).naturality f g

#print axioms CatLib.FusionMultiplicity.Rules.Presentation.monoidalCategory
#print axioms CatLib.FusionMultiplicity.Rules.Presentation.monoidalFunctor
#print axioms CatLib.FusionMultiplicity.Rules.presentationOfMultiplicities
#print axioms CatLib.TambaraYamagami.presentationOfFusion
#print axioms CatLib.TambaraYamagami.presentationOfFusionLineIso
#print axioms recovered

end Tests.TambaraYamagamiPresentation
