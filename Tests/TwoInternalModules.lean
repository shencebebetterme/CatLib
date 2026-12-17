/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:02:21 +08:00
-/
import CatLib.TwoCategory.TwoVect.Modules

/-! Client tests for module objects in 2Vect. -/
open CategoryTheory MonoidalCategory CatLib CatLib.TwoCategory
open CatLib.TwoCategory.TwoVect
open scoped MonoidalLeftAction
noncomputable section
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] {A : TwoVect.{u,u+1} k}

example (R : TwoVect.Algebra A) :
    letI := R.monoidal
    Biequivalence R.LeftModules (ModCat.{u,u+1} k A.carrier) :=
  R.moduleBiequivalence

variable [MonoidalCategory A.carrier]
open InternalModule

example (N : ModCat.{u,u+1} k A.carrier) :
    Bicategory.Equivalence (internalize N).external N :=
  externalInternalize N

example (P : InternalModule A) (a : A) (m : P.external) :
    a ⊙ₗ m = P.act.obj.obj ((deligne A P.space).tensor.obj.obj (a, m)) :=
  P.external_action a m

example (P : InternalModule A) (a b c : A) (m : P.external) :
    (α_ a b c).hom ⊵ₗ m ≫ (P.assoc a (b ⊗ c) m).hom ≫ a ⊴ₗ (P.assoc b c m).hom =
      (P.assoc (a ⊗ b) c m).hom ≫ (P.assoc a b (c ⊙ₗ m)).hom :=
  MonoidalLeftAction.associator_actionHom a b c m

example (P : InternalModule A) (a : A) (m : P.external) :
    (ρ_ a).hom ⊵ₗ m = (P.assoc a (𝟙_ A.carrier) m).hom ≫ a ⊴ₗ (P.unit m).hom :=
  MonoidalLeftAction.rightUnitor_actionHom a m

example (P Q : InternalModule A) (F : P ⟶ Q) :
    tensorHom (𝟙 A) (underlying (P := P) (Q := Q) F) ≫ Q.act ≅
      P.act ≫ underlying (P := P) (Q := Q) F :=
  lineator (P := P) (Q := Q) F

example (P Q : InternalModule A) {F G : P ⟶ Q} (η : F ⟶ G) :
    (InternalModule.forget A).map F ⟶ (InternalModule.forget A).map G :=
  (InternalModule.forget A).map₂ η

example (P Q : InternalModule A) {F G : P ⟶ Q} (η : F ⟶ G) :
    IsModuleNatTrans A.carrier ((restrict A).map₂ η).hom.hom :=
  ((restrict A).map₂ η).hom.comm

#print axioms TwoVect.Algebra.moduleBiequivalence
#print axioms InternalModule.externalInternalize
#print axioms InternalModule.restrict_isBiequivalence
#print axioms InternalModule.forget
#print axioms InternalModule.lineator
#print axioms InternalModule.lineator_restrict
#print axioms InternalModule.lineator_unique
