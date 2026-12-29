/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:09:52 +08:00
-/
module

public import CatLib.FusionCategory.Morita.EnvelopingCenter
public import CatLib.FusionCategory.MoritaWitness
public import CatLib.TensorCategory.Center.MarkedDualRealization
public import CatLib.TensorCategory.KongZheng.FullyFaithful.Comparison

/-! # From closed pairs of centers to marked enveloping modules

The two Deligne product presentations differ in the choice of the
reversed factor. Comparing them gives an equivalence reversing the
braiding. Realizing that equivalence gives an action of the enveloping
category with the original pair of central functors.

See Kong–Zheng, *The center functor is fully faithful*, §3 (R965).
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open TensorCategory DualModuleCategory FusionCenter MonoidallyIsomorphic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000
set_option synthInstance.maxSize 4096
universe v
variable {k : Type*} [Field k]

section
variable {A B U V : Type*} [Category.{v} A] [Category.{v} B] [Category.{v} U] [Category.{v} V]
    [Preadditive A] [Preadditive B] [Preadditive U] [Preadditive V]
    [Linear k A] [Linear k B] [Linear k U] [Linear k V]
    [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory U] [MonoidalCategory V]
    [MonoidalPreadditive U] [MonoidalPreadditive V]
    [BraidedCategory A] [BraidedCategory B] [BraidedCategory U] [BraidedCategory V]

/-- Switching the reversed factor on a braided Deligne product
reverses the braiding on its comparison equivalence. -/
theorem TensorCategory.IsDeligneProduct.exists_reversing_equivalence
    {J : A × B ⥤ U} [J.Monoidal] {P : A × B ⥤ V} [P.Monoidal]
    (j : IsDeligneProduct k J) (bj : letI := reverseBraiding B; IsProdBraided J)
    (p : IsDeligneProduct k P) (bp : letI := reverseBraiding A; IsProdBraided P) :
    ∃ (F : U ⥤ V) (_ : F.Monoidal) (_ : F.IsEquivalence) (_ : F.Additive) (_ : F.Linear k),
      RealizesCenterAction.ReversesBraiding F ∧ MonoidallyIsomorphic (J ⋙ F) P := by
  let b :
      letI := reverseBraiding B
      letI := productBraiding A B
      letI := reverseBraiding V
      P.Braided := by
    let := reverseBraiding A
    let := productBraiding A B
    let : P.Braided := bp.braided
    exact PositiveAction.reverseBoth P
  let := reverseBraiding B
  let := productBraiding A B
  let := reverseBraiding V
  let : P.Braided := b
  have pb : IsProdBraided P := fun X X' Y Y' =>
    Functor.LaxBraided.braided (F := P) (X, Y) (X', Y')
  obtain ⟨F, _, e, eq, add, lin, he⟩ := j.exists_monoidal_equivalence bj p pb
  exact ⟨F, inferInstance, eq, add, lin, fun Y Z =>
    Functor.LaxBraided.braided (F := F) Y Z, ⟨e, he⟩⟩

end

attribute [local instance] MultifusionCategory.reverseTensor
attribute [local instance] RealizesCenterAction.markedRex

variable [IsAlgClosed k] [CharZero k] {C D : Type*} {E X : Type v}
    [Category.{v} C] [Category.{v} D] [Category.{v} E] [Category.{v} X]
    [MultifusionCategory k C] [MultifusionCategory k D] [MultifusionCategory k E]
    [MultifusionCategory k X]

/-- A closed pair is realized on a module over the prescribed enveloping
category. The comparison is monoidal on the product, including mixed pairs. -/
theorem DeligneTensorProduct.exists_module_of_centerPair
    (T : DeligneTensorProduct.{v,v} k C Dᴹᵒᵖ E) [T.tensor.obj.Monoidal]
    (p : IsDeligneProduct k T.tensor.obj)
    (hc : IsIndecomposableMultitensorCategory C) (hd : IsIndecomposableMultitensorCategory D)
    (nc : ¬ IsZero (𝟙_ C)) (nd : ¬ IsZero (𝟙_ D))
    (P : Center C × Center D ⥤ Center X) [P.Monoidal] (h : IsDeligneProduct k P)
    (b : letI := reverseBraiding (Center C); IsProdBraided P) :
    ∃ (N : Type v) (_ : Category.{v} N) (_ : Abelian N) (_ : Linear k N)
      (_ : MonoidalLeftAction E N) (_ : LinearModuleCategory E N k)
      (_ : FiniteAbelianCategory k N) (_ : ∀ n : N, IsFiniteSemisimple n)
      (_ : ∃ n : N, ¬ IsZero n)
      (G : X ⥤ DualModuleCategory E N k) (_ : G.Monoidal) (_ : G.IsEquivalence)
      (_ : G.Additive) (_ : G.Linear k),
      MonoidallyIsomorphic (T.envelopingCenter ⋙ centerAction E N k) (P ⋙ mapEquivalence G) := by
  have ne : ¬ IsZero (𝟙_ E) := by
    intro z
    have d : ¬ IsZero (𝟙_ Dᴹᵒᵖ) := fun h => nd ((unmopFunctor D).map_isZero h)
    exact p.id_ne_zero (mt (IsZero.iff_id_eq_zero _).mpr nc)
      (mt (IsZero.iff_id_eq_zero _).mpr d)
      ((IsZero.iff_id_eq_zero _).mp (z.of_iso (Functor.Monoidal.εIso T.tensor.obj).symm))
  let j := T.isDeligneProduct_envelopingCenter p hc hd nc nd
  obtain ⟨F, _, _, _, _, bf, e⟩ := j.exists_reversing_equivalence T.envelopingCenter_braided h b
  obtain ⟨N, _, _, _, _, _, _, ex, nz, G, _, _, _, _, i⟩ :=
    RealizesCenterAction.of_indecomposable F (p.indecomposable hc hd.reverse) ne bf
  let : Projective (𝟙_ E) := projective_of_semisimple (IsMultifusionCategory.semisimple k) _
  exact ⟨N, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ex.semisimple k, nz, G, inferInstance, inferInstance, inferInstance, inferInstance,
    (i.whiskerLeft T.envelopingCenter).trans <|
      (assoc _ _ _).symm.trans (e.whiskerRight (mapEquivalence G))⟩

end CatLib
