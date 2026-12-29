/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:12:31 +08:00
-/
module

public import CatLib.FusionCategory.Deligne.Small
public import CatLib.FusionCategory.Morita.ClosedEnveloping
public import CatLib.FusionCategory.Morita.EnvelopingComparison
public import CatLib.FusionCategory.Morita.EnvelopingModule

/-! # Realization of closed center pairs

The marked module over the enveloping category restricts to the
desired bimodule. Transporting its action along the restriction
comparison gives a tensor equivalence to bimodule endofunctors
over the two centers.

See Kong–Zheng, *The center functor is fully faithful*, §3, and
quantum-topology R965 (4934c65).
-/

@[expose] public section
noncomputable section
namespace CatLib.FiniteSemisimpleBimoduleCategory
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open TensorCategory DualModuleCategory FusionCenter MonoidallyIsomorphic
attribute [local instance] MultifusionCategory.reverseTensor RealizesCenterAction.markedRex
  endofunctorMonoidalCategory monoidalOppositeLeftAction
  linearModule rightAdd oppositeEnd_monoidalPreadditive oppositeEnd_monoidalLinear
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 4096
universe v

private theorem transport_comparison {I X Y Z : Type*}
    [Category* I] [Category* X] [Category* Y] [Category* Z]
    [MonoidalCategory I] [MonoidalCategory X] [MonoidalCategory Y] [MonoidalCategory Z]
    {P : I ⥤ Center X} [P.Monoidal] {Q : I ⥤ Center Y} [Q.Monoidal]
    {G : X ⥤ Y} [G.Monoidal] [G.IsEquivalence]
    (e : MonoidallyIsomorphic Q (P ⋙ mapEquivalence G))
    (L : Y ⥤ Z) [L.Monoidal] [L.IsEquivalence] :
    MonoidallyIsomorphic (Q ⋙ mapEquivalence L) (P ⋙ mapEquivalence (G ⋙ L)) := by
  have u : MonoidallyIsomorphic (mapEquivalence G ⋙ mapEquivalence L) (mapEquivalence (G ⋙ L)) :=
    ⟨mapEquivalenceComp G L, inferInstance⟩
  exact (e.whiskerRight _).trans <| (assoc _ _ _).trans (u.whiskerLeft P)

variable {k : Type*} [Field k] {C D X : Type v}
    [Category.{v} C] [Category.{v} D] [Category.{v} X]
    [MultifusionCategory k C] [MultifusionCategory k D] [MultifusionCategory k X]

private theorem realize_with_presentation
    {E : Type v} [Category.{v} E] [MultifusionCategory k E]
    (T : DeligneTensorProduct.{v,v} k C Dᴹᵒᵖ E) [T.tensor.obj.Monoidal]
    {P : Center C × Center D ⥤ Center X} [P.Monoidal]
    {N : Type v} [Category.{v} N] [Abelian N] [Linear k N]
    [MonoidalLeftAction E N] [LinearModuleCategory E N k]
    (G : X ⥤ DualModuleCategory E N k) [G.Monoidal] [G.IsEquivalence]
    [G.Additive] [G.Linear k]
    (e : MonoidallyIsomorphic (T.envelopingCenter ⋙ centerAction E N k) (P ⋙ mapEquivalence G))
    (M : FiniteSemisimpleBimoduleCategory.{v,v} k C D)
    [MonoidalLeftAction E M.carrier] [LinearModuleCategory E M.carrier k]
    (R : ModuleEquivalence E N M.carrier)
    (q : PairInterchange.Presentation (BimoduleCategory.pairInterchange C D M.carrier)
      (T.tensor.obj ⋙ curriedActionMop E M.carrier)) :
    ∃ (F : X ⥤ (BimoduleFunctor C D M.carrier M.carrier)ᴹᵒᵖ)
      (_ : F.Monoidal) (_ : F.Additive) (_ : F.Linear k) (_ : F.IsEquivalence),
      MonoidallyIsomorphic M.centerPair (P ⋙ mapEquivalence F) := by
  let : R.toFunctor.Linear k := ModuleFunctor.linearOfAction k R.toModuleFunctor
  let L := (R.dualEquivalence k).functor
  let : R.toFunctor.Additive := Functor.additive_of_preserves_binary_products _
  let : L.Additive := ⟨by
    intro A B f g
    apply Quiver.Hom.unmop_inj
    apply ObjectProperty.hom_ext
    apply ModuleFunctor.Hom.ext
    ext m
    exact R.toFunctor.map_add⟩
  let := T.dualToBimodule_isEquivalence q M.endofunctor_rightExact
  let U := T.dualToBimodule q
  refine ⟨(G ⋙ L) ⋙ U, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  have a : MonoidallyIsomorphic (T.envelopingCenter ⋙ centerAction E M.carrier k)
      (P ⋙ mapEquivalence (G ⋙ L)) :=
    ((ModuleFunctor.conjugate_centerAction R k).whiskerLeft T.envelopingCenter).trans <|
      (assoc _ _ _).symm.trans (transport_comparison e L)
  exact (EnvelopingAction.compare T M q).trans <|
    (assoc _ _ _).symm.trans (transport_comparison a U)

/-- **Realization of a closed pair of centers** (Kong–Zheng).
Every closed pair from the reversed center of `C` and the center of `D`
is induced by a nonzero finite semisimple `(C,D)`-bimodule, up to a
linear tensor equivalence and a monoidal comparison of the given pair. -/
theorem exists_of_centerPair [IsAlgClosed k] [CharZero k]
    (hc : IsIndecomposableMultitensorCategory C) (hd : IsIndecomposableMultitensorCategory D)
    (nc : ¬ IsZero (𝟙_ C)) (nd : ¬ IsZero (𝟙_ D))
    (P : Center C × Center D ⥤ Center X) [P.Monoidal] (h : IsDeligneProduct k P)
    (b : letI := reverseBraiding (Center C); IsProdBraided P) :
    ∃ (M : FiniteSemisimpleBimoduleCategory.{v,v} k C D) (_ : ∃ m : M.carrier, ¬ IsZero m)
      (F : X ⥤ (BimoduleFunctor C D M.carrier M.carrier)ᴹᵒᵖ)
      (_ : F.Monoidal) (_ : F.Additive) (_ : F.Linear k) (_ : F.IsEquivalence),
      MonoidallyIsomorphic M.centerPair (P ⋙ mapEquivalence F) := by
  obtain ⟨E, _, _, J, mon, p⟩ := exists_multifusionDeligne k C Dᴹᵒᵖ
  let (X : C) : Projective X := projective_of_semisimple (IsMultifusionCategory.semisimple k) _
  let (Y : Dᴹᵒᵖ) : Projective Y := projective_of_semisimple (IsMultifusionCategory.semisimple k) _
  let (Z : E) : Projective Z := projective_of_semisimple (IsMultifusionCategory.semisimple k) _
  let T : DeligneTensorProduct.{v,v} k C Dᴹᵒᵖ E := p.universal
  let : T.tensor.obj.Monoidal := mon
  obtain ⟨N, _, _, _, _, _, _, s, ⟨n, nz⟩, G, _, _, _, _, e⟩ :=
    T.exists_module_of_centerPair p hc hd nc nd P h b
  obtain ⟨M, _, _, ⟨R⟩, ⟨q⟩⟩ := exists_of_enveloping p N s
  refine ⟨M, ⟨R.toFunctor.obj n, ?_⟩, realize_with_presentation T G e M R q⟩
  intro z
  apply nz
  rw [IsZero.iff_id_eq_zero]
  exact R.toFunctor.map_injective (z.eq_of_src _ _)

end CatLib.FiniteSemisimpleBimoduleCategory
