/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 09:40:54 +08:00
-/
module

public import CatLib.FusionCategory.FlattenExtension
public import CatLib.FusionCategory.CondensationTransport

/-! # Two-step condensation and restriction of scalars

For a connected étale extension `A → B`, identify the local category of
the relative algebra after any linear braided comparison of the first
condensation. Forgetting the second step corresponds naturally to
restriction of scalars along the original extension.
-/

@[expose] public section
noncomputable section
namespace CatLib.LocalModules
open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] {A B : C}
    [MonObj A] [IsCommMonObj A] [MonObj B] [IsCommMonObj B]
    (ha : IsConnectedEtaleAlgebraObject k A) (u : A ⟶ B) [IsMonHom u]

local notation "L" => fromExtension u

/-- Restriction along the extension map recovers the underlying local
module, with identity components on the ambient carriers. -/
def flattenRestriction :
    letI := braidedFusion k A ha
    letI := (braidedFusion k A ha).rigid
    (flattenExtension ha u).equiv.functor ⋙ restrictScalars u ≅ forget (L).X := by
  let := braidedFusion k A ha
  let := (braidedFusion k A ha).rigid
  refine NatIso.ofComponents (fun M => ?_) ?_
  · apply (IsLocalModule A).isoMk
    refine Monad.Algebra.isoMk (Iso.refl _) ?_
    change (𝟙 _ ▷ A) ≫ M.obj.A.obj.a =
      (M.obj.A.obj.A ◁ u ≫ M.obj.A.obj.A ◁ 𝟙 B ≫ ((flatten A (L)).obj M.obj).a) ≫ 𝟙 _
    rw [id_whiskerRight,whiskerLeft_id,Category.id_comp,Category.id_comp,Category.comp_id]
    exact (flatten_restrict_action A (L) M.obj).symm
  · intro M N f
    apply (IsLocalModule A).hom_ext
    apply Monad.Algebra.Hom.ext
    change f.hom.f.hom.f ≫ 𝟙 _ = 𝟙 _ ≫ f.hom.f.hom.f
    rw [Category.comp_id,Category.id_comp]

variable {D : Type*} [Category* D] [FusionCategory k D] [BraidedCategory D]
    {Z : D} [MonObj Z] [IsCommMonObj Z]
    (E : LinearBraidedEquivalence k (LocalModules A) D)
    (hb : IsConnectedEtaleAlgebraObject k B)
    (i : E.equiv.functor.mapMon.obj (fromExtension u).toMon ≅ Mon.mk Z)

/-- A direct condensation at `B` realized as a condensation at the image
of its algebra relative to `A`. -/
def relativeCondensation : LinearBraidedEquivalence k (LocalModules B) (LocalModules Z) := by
  let := braidedFusion k A ha
  let := (braidedFusion k A ha).rigid
  let c := fromExtension_connectedEtale k A u hb
  let := (L).comm
  exact (flattenExtension ha u).symm.trans
    (E.condensationEquivalence (A := (L).X) (B := Z) c.1.2 i)

/-- The natural comparison over the first stage of the tower. -/
def relativeCondensationForget :
    (relativeCondensation ha u E hb i).equiv.functor ⋙ forget Z ≅
      restrictScalars u ⋙ E.equiv.functor := by
  let := braidedFusion k A ha
  let := (braidedFusion k A ha).rigid
  let T := (flattenExtension ha u).equiv
  let a := Functor.isoWhiskerLeft T.inverse (flattenRestriction ha u).symm ≪≫
    T.invFunIdAssoc (restrictScalars u)
  exact Functor.isoWhiskerRight a E.equiv.functor

end CatLib.LocalModules
