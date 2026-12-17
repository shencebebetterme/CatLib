/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:38:36 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.DeligneBiexact
public import CatLib.CategoryTheory.Abelian.DeligneMultilinear

/-! # Biexactness from exterior slices of a Deligne product

In a length category, a natural transformation between exact functors is
monic on every object if it is monic on simples. Applying this to slices
of a bilinear functor allows the exactness test in EGNO 1.11.2(v) to be
used again in the second variable of EGNO 4.6.1.
-/

@[expose] public section
noncomputable section
namespace CatLib.DeligneTensorProduct
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
  preservesBinaryBiproducts_of_preservesBinaryCoproducts

universe v l
variable {k : Type l} [Field k]

private theorem mono_on_length {E A : Type*} [Category* E] [Category* A] [Abelian E] [Abelian A]
    {F G : E ⥤ A} [F.Additive] [G.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] (a : F ⟶ G) (h : ∀ X, Simple X → Mono (a.app X))
    {X : E} (finite : HasFiniteLength X) : Mono (a.app X) := by
  obtain ⟨s⟩ := finite
  induction s with
  | zero hx => exact ⟨fun _ _ eq => (F.map_isZero hx).eq_of_tgt _ _⟩
  | snoc S hs simple prev ih =>
    have := hs.mono_f
    have := hs.epi_g
    have : Mono (S.map F).f := inferInstanceAs (Mono (F.map S.f))
    have : Mono (S.map G).f := inferInstanceAs (Mono (G.map S.f))
    have : Mono (S.mapNatTrans a).τ₁ := ih
    have : Mono (S.mapNatTrans a).τ₃ := h _ simple
    exact ShortComplex.mono_τ₂_of_exact_of_mono (S.mapNatTrans a) (hs.map F).exact

private theorem leftExact_of_map_mono {E A : Type*} [Category* E] [Category* A] [Abelian E] [Abelian A]
    (F : E ⥤ A) [F.Additive] [PreservesFiniteColimits F]
    (h : ∀ {X Y : E} (f : X ⟶ Y), Mono f → Mono (F.map f)) :
    PreservesFiniteLimits F := by
  apply (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono F).mpr
  intro S hs
  exact ⟨((Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi F).mp
    inferInstance S hs).1, h _ hs.mono_f⟩

variable {C D E : Type*} [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [Abelian C] [Abelian D] [Abelian E] [Linear k C] [Linear k D] [Linear k E]
    (T : DeligneTensorProduct.{v,max (v+1) l} k C D E)
    [LocallyFinite k C] [LocallyFinite k D] [LocallyFinite k E]
    {A : Type*} [Category* A] [Abelian A] [Linear k A] (c : IsSplit k C)
    (F : E ⥤ E ⥤ A) (rex : IsRightExactBilinear (k := k) F)

local notation "J" => T.tensor.obj

include c rex in
/-- Test the exactness of a bilinear functor by holding an exterior
object fixed on either side. -/
theorem exact_of_exterior_slices
    (left : ∀ x, PreservesFiniteLimits (F.obj ((J).obj x)))
    (right : ∀ y, PreservesFiniteLimits (F.flip.obj ((J).obj y))) (X : E) :
    PreservesFiniteLimits (F.obj X) := by
  let : PreservesFiniteColimits (F.obj X) := (rex.1 X).1
  let : (F.obj X).Additive := Functor.additive_of_preservesBinaryBiproducts _
  have mono {y z : C × D} (f : (J).obj y ⟶ (J).obj z) (mf : Mono f) :
      Mono ((F.obj X).map f) := by
    let : PreservesFiniteColimits (F.flip.obj ((J).obj y)) := (rex.2 _).1
    let : PreservesFiniteColimits (F.flip.obj ((J).obj z)) := (rex.2 _).1
    let : (F.flip.obj ((J).obj y)).Additive := Functor.additive_of_preservesBinaryBiproducts _
    let : (F.flip.obj ((J).obj z)).Additive := Functor.additive_of_preservesBinaryBiproducts _
    let := right y
    let := right z
    apply mono_on_length (F.flip.map f) _ (LocallyFinite.finite_length (k := k) X)
    intro S s
    obtain ⟨U,V,_,_,⟨e⟩⟩ := T.exists_iso_simple_pair c S
    have := left (U,V)
    have : Mono ((F.flip.map f).app ((J).obj (U,V))) :=
      inferInstanceAs (Mono ((F.obj ((J).obj (U,V))).map f))
    exact mono_of_mono_fac ((F.flip.map f).naturality e.inv).symm
  apply T.preservesFiniteLimits_of_biexact c
  · intro Y
    let : PreservesFiniteColimits (Prod.sectL C Y ⋙ J) := (T.tensor.property.1 Y).1
    let : (Prod.sectL C Y ⋙ J).Additive := T.tensor.additiveLeft _
    let := (T.exterior_biexact.1 Y)
    apply leftExact_of_map_mono ((Prod.sectL C Y ⋙ J) ⋙ F.obj X)
    intro Z W f hf
    exact mono ((Prod.sectL C Y ⋙ J).map f) (by infer_instance)
  · intro Z
    let : PreservesFiniteColimits (Prod.sectR Z D ⋙ J) := (T.tensor.property.2 Z).1
    let : (Prod.sectR Z D ⋙ J).Additive := T.tensor.additiveRight _
    let := (T.exterior_biexact.2 Z)
    apply leftExact_of_map_mono ((Prod.sectR Z D ⋙ J) ⋙ F.obj X)
    intro Y W f hf
    exact mono ((Prod.sectR Z D ⋙ J).map f) (by infer_instance)

end CatLib.DeligneTensorProduct
