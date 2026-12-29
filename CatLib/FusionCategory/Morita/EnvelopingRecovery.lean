/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 11:56:50 +08:00
-/
module

public import CatLib.FusionCategory.Morita.EnvelopingComparison
public import CatLib.FusionCategory.Morita.BimoduleEnveloping
public import CatLib.CategoryTheory.Monoidal.DeligneReflection
public import CatLib.TensorCategory.Center.FiniteBraidedLift
public import CatLib.TensorCategory.Module.ActionEnd.OrbitReconstruction

/-! # Recovering the enveloping action from a central comparison

An equivalence over the closed pair recovers a comparison of the
underlying central translations on all pure pairs. The Deligne
universal property extends this comparison to the entire center.
-/

@[expose] public section
noncomputable section
namespace CatLib.EnvelopingAction
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
open FusionCenter MonoidallyIsomorphic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4800
set_option synthInstance.maxSize 4096

section
variable {A B X Y E W : Type*} [Category* A] [Category* B] [Category* X] [Category* Y]
    [Category* E] [Category* W] [MonoidalCategory A] [MonoidalCategory B]
    [MonoidalCategory X] [MonoidalCategory Y] [MonoidalCategory E] [MonoidalCategory W]
    (s : W ⥤ E) [s.Monoidal]
    (F : E ⥤ Center A) [F.Monoidal] (G : E ⥤ Center B) [G.Monoidal]
    (K : A ⥤ X) [K.Monoidal] [K.IsEquivalence]
    (L : B ⥤ Y) [L.Monoidal] [L.IsEquivalence]
    (H : X ⥤ Y) [H.Monoidal] [H.IsEquivalence]

theorem forget_post :
    MonoidallyIsomorphic ((s ⋙ F ⋙ mapEquivalence K) ⋙ Center.forget _)
      ((s ⋙ F ⋙ Center.forget _) ⋙ K) := by
  exact (assoc s _ _).trans <|
    (((assoc F _ _).trans <|
      ((induction_forget K).whiskerLeft F).trans <|
      (assoc F _ _).symm).whiskerLeft s).trans (assoc s _ _).symm

/-- Remove the transported half-braidings and pass to the given models
of the two underlying categories. -/
theorem compare_under
    (w : MonoidallyIsomorphic (s ⋙ G ⋙ mapEquivalence L)
      ((s ⋙ F ⋙ mapEquivalence K) ⋙ mapEquivalence H)) :
    letI : L.asEquivalence.functor.Monoidal := inferInstanceAs L.Monoidal
    letI := L.asEquivalence.inverseMonoidal
    MonoidallyIsomorphic (s ⋙ G ⋙ Center.forget _)
      (s ⋙ (F ⋙ Center.forget _) ⋙ K ⋙ H ⋙ L.asEquivalence.inverse) := by
  let : L.asEquivalence.functor.Monoidal := inferInstanceAs L.Monoidal
  let := L.asEquivalence.inverseMonoidal
  have a := (forget_post s G L).symm.trans (w.whiskerRight (Center.forget _))
  have b := (assoc (s ⋙ F ⋙ mapEquivalence K) (mapEquivalence H) (Center.forget _)).trans <|
    ((induction_forget H).whiskerLeft _).trans <|
    (assoc _ _ H).symm.trans ((forget_post s F K).whiskerRight H)
  let U := s ⋙ G ⋙ Center.forget _
  have c : MonoidallyIsomorphic U ((U ⋙ L) ⋙ L.asEquivalence.inverse) :=
    (MonoidallyIsomorphic.rightUnitor U).symm.trans <| ((unit L.asEquivalence).whiskerLeft U).trans (assoc _ _ _).symm
  exact c.trans <| ((a.trans b).whiskerRight L.asEquivalence.inverse).trans <|
    (assoc _ _ _).trans <| (assoc _ _ _).trans (assoc _ _ _)

end

open DualModuleCategory TensorCategory
attribute [local instance] endofunctorMonoidalCategory monoidalOppositeLeftAction
  MultifusionCategory.reverseTensor centerRigid Abelian.hasFiniteBiproducts
  FiniteSemisimpleBimoduleCategory.linearModule FiniteSemisimpleBimoduleCategory.rightAdd
  actionLeft_preservesFiniteColimits ActionEnd.additiveRight
universe v
variable {k : Type*} [Field k] [IsAlgClosed k] [CharZero k] {C D : Type*} {E : Type v}
    [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [MultifusionCategory k C] [MultifusionCategory k D] [MultifusionCategory k E]
    (T : DeligneTensorProduct.{v,v} k C Dᴹᵒᵖ E) [T.tensor.obj.Monoidal]
    (M N : FiniteSemisimpleBimoduleCategory.{v,v} k C D)
    [MonoidalLeftAction E M.carrier] [LinearModuleCategory E M.carrier k]
    [MonoidalLeftAction E N.carrier] [LinearModuleCategory E N.carrier k]
    (q : PairInterchange.Presentation (BimoduleCategory.pairInterchange C D M.carrier)
      (T.tensor.obj ⋙ curriedActionMop E M.carrier))
    (r : PairInterchange.Presentation (BimoduleCategory.pairInterchange C D N.carrier)
      (T.tensor.obj ⋙ curriedActionMop E N.carrier))
    (H : (BimoduleFunctor C D M.carrier M.carrier)ᴹᵒᵖ ⥤ (BimoduleFunctor C D N.carrier N.carrier)ᴹᵒᵖ)
    [H.Monoidal] [H.Additive] [H.Linear k] [H.IsEquivalence]

include q r in
/-- The comparison on pairs determines the module over the enveloping
category up to module equivalence, including decomposable modules. -/
theorem recover
    (p : IsDeligneProduct k T.tensor.obj)
    (hc : IsIndecomposableMultitensorCategory C) (hd : IsIndecomposableMultitensorCategory D)
    (nc : ¬ IsZero (𝟙_ C)) (nd : ¬ IsZero (𝟙_ D))
    (w : MonoidallyIsomorphic N.centerPair (M.centerPair ⋙ mapEquivalence H)) :
    Nonempty (ModuleEquivalence E M.carrier N.carrier) := by
  let K := T.dualToBimodule q
  let L := T.dualToBimodule r
  let : K.IsEquivalence := T.dualToBimodule_isEquivalence q M.endofunctor_rightExact
  let : L.IsEquivalence := T.dualToBimodule_isEquivalence r N.endofunctor_rightExact
  let : L.asEquivalence.functor.Monoidal := show L.Monoidal from inferInstance
  let : L.asEquivalence.functor.Additive := show L.Additive from inferInstance
  let : L.asEquivalence.functor.Linear k := show L.Linear k from inferInstance
  let := L.asEquivalence.inverseMonoidal
  let F := K ⋙ H ⋙ L.asEquivalence.inverse
  have e := (compare T N r).symm.trans <| w.trans <|
    (compare T M q).whiskerRight (mapEquivalence H)
  have h := compare_under T.envelopingCenter (centerAction E M.carrier k)
    (centerAction E N.carrier k) K L H e
  let := (fusion_center_of_indecomposable k hc ⟨_, nc⟩).1
  let := (fusion_center_of_indecomposable k hd ⟨_, nd⟩).1
  have ne : ¬ IsZero (T.tensor.obj.obj (𝟙_ C, 𝟙_ Dᴹᵒᵖ)) := by
    rw [IsZero.iff_id_eq_zero]
    exact p.id_ne_zero (mt (IsZero.iff_id_eq_zero _).mpr nc)
      (mt (IsZero.iff_id_eq_zero _).mpr (fun h => nd ((unmopFunctor D).map_isZero h)))
  let := (fusion_center_of_indecomposable k (p.indecomposable hc hd.reverse) ⟨_, ne⟩).1
  let (X : Center C) : Projective X := projective_of_semisimple (IsMultifusionCategory.semisimple k) _
  let (X : Center D) : Projective X := projective_of_semisimple (IsMultifusionCategory.semisimple k) _
  let (X : Center E) : Projective X := projective_of_semisimple (IsMultifusionCategory.semisimple k) _
  let J : DeligneTensorProduct.{v,v} k (Center C) (Center D) (Center E) :=
    (T.isDeligneProduct_envelopingCenter p hc hd nc nd).universal
  let : J.tensor.obj.Monoidal := show T.envelopingCenter.Monoidal from inferInstance
  let d := multifusionOfSemisimple (C := E) k N.semisimple
  let := d.rigid
  let := d.abelian
  let := d.monoidalPreadditive
  let G := centerAction E N.carrier k ⋙ Center.forget _
  let R := (centerAction E M.carrier k ⋙ Center.forget _) ⋙ F
  let : PreservesFiniteColimits G := (Semisimple.exact_of_semisimple
    (IsMultifusionCategory.semisimple k) G).2
  let : PreservesFiniteColimits R := (Semisimple.exact_of_semisimple
    (IsMultifusionCategory.semisimple k) R).2
  exact ActionEnd.reconstruct_of_action (k := k)
    (fun _ _ _ => projective_of_semisimple M.semisimple _)
    (fun _ _ _ => projective_of_semisimple N.semisimple _)
    F (J.monoidallyIsomorphic_of_exterior (F := G) (G := R) h)

end CatLib.EnvelopingAction
