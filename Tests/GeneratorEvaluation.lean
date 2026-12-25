/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 09:30:03 +08:00
-/
import papers.P1997_Davydov_TwistingMonoidalStructures.Main

/-! # Evaluation of natural transformations on a generator -/

noncomputable section
open CatLib CatLib.DavydovYetter
open CategoryTheory Limits MonoidalCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

open Endomorphisms
universe u
variable {k : Type u} [CommRing k] {C D : Type*} [Category* C] [Category.{u} D]
  [Abelian C] [Abelian D] [Linear k D]

example (P : C) [Projective P] (p : GeneratesByFiniteSums P) (H : C ⥤ D)
    [H.Additive] [PreservesFiniteColimits H] (t : End H) :
    (finiteEquiv k P H p t).val.asHom = t.asHom.app P := rfl

example [MonoidalLeftAction (ModuleCat k) C] [MonoidalLeftAction (ModuleCat k) D]
    (q : Copower.Generators k D) (H : C ⥤ D) [H.Additive] [PreservesFiniteColimits H]
    (L : ModuleCat k ⥤ C) (U : C ⥤ ModuleCat k) (a : L ⊣ U)
    [L.Additive] [U.Additive] [U.Faithful] [L.LeftLinear (ModuleCat k)]
    [U.LeftLinear (ModuleCat k)] [H.LeftLinear (ModuleCat k)] :
    End H ≃ₐ[k] commutant k H (L.obj (ModuleCat.of k k)) :=
  generatorEquiv q H a

#print axioms Copower.presented
#print axioms Copower.System.action
#print axioms Copower.standard
#print axioms Copower.adjunction
#print axioms Copower.comparison_isIso
#print axioms Copower.leftLinear
#print axioms Copower.module_transformation
#print axioms Endomorphisms.evaluation
#print axioms Endomorphisms.mem_commutant
#print axioms Endomorphisms.evaluation_bijective_iff
#print axioms Endomorphisms.separatorEquiv
#print axioms Endomorphisms.coseparatorEquiv
#print axioms Endomorphisms.finiteEquiv
#print axioms Endomorphisms.cofiniteEquiv
#print axioms Endomorphisms.extension_iff
#print axioms Endomorphisms.coextension_iff
#print axioms Endomorphisms.extends_regular
#print axioms Endomorphisms.isIso_of_regular
#print axioms Endomorphisms.free_entry_induction
#print axioms Endomorphisms.projective_extension
#print axioms Endomorphisms.projectiveEquiv
#print axioms Endomorphisms.generatorEquiv
#print axioms Endomorphisms.generatorEquiv_apply
#print axioms Endomorphisms.cofree_entry_iff
#print axioms Endomorphisms.injective_extension
#print axioms Endomorphisms.detects_of_projective
#print axioms Endomorphisms.finiteCoefficientEquiv
#print axioms Endomorphisms.cogeneratorEquiv
