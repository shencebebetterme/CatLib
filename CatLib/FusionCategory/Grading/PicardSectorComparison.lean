/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:26:47 +08:00
-/
module

public import CatLib.FusionCategory.Morita.PicardNerve
public import CatLib.FusionCategory.Grading.PicardComponentAction

/-! # Arbitrary balanced pairings in the Picard boundary presentation

A compatible pairing determines one multiplication arrow for the monoidal
structure used by the Picard boundary equivalence. Comparing it with the
chosen relative product identifies this arrow, the balanced squares and
the reassociation cells without changing the edge representatives.

See Etingof, Nikshych and Ostrik, *Fusion categories and homotopy theory*,
§8, and quantum-topology R1133 (4934c65).
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardModule
open CategoryTheory MonoidalCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u
variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]
    (nd : IsMugerNondegenerate C)
    {M N X M' N' X' : PicardModule k C}

/-- The specified relative product as a pairing in the positive presentation. -/
def relativePairing (M N : PicardModule k C) : Pairing M N (M.product N) :=
  ⟨_,relativeProduct_isModuleProduct.{u,u+1} nd⟩

/-- Push the chosen product along the arrow labeling a triangle. -/
def trianglePairing (v : M.product N ⟶ X) : Pairing M N X :=
  ⟨triangleProduct.{u,u+1} nd M N X v,
    (relativePairing nd M N).property.changeTarget (triangleEquivalence.{u,u+1} M N X v)⟩

/-- The multiplication arrow of an arbitrary pairing in the boundary presentation. -/
def sectorHom (t : Pairing M N X) : M.product N ⟶ X :=
  inv (relativePairing nd M N).property.toHom ≫ t.property.toHom

@[reassoc] theorem relativePairing_sectorHom (t : Pairing M N X) :
    (relativePairing nd M N).property.toHom ≫ sectorHom nd t = t.property.toHom :=
  IsIso.hom_inv_id_assoc _ _

theorem sectorHom_eq_iff (t : Pairing M N X) (v : M.product N ⟶ X) :
    sectorHom nd t = v ↔ t.val.IsEquivalent (triangleProduct.{u,u+1} nd M N X v) := by
  refine Iff.trans ?_ (t.property.toHom_eq_iff (trianglePairing nd v).property)
  rw [← cancel_epi (relativePairing nd M N).property.toHom, relativePairing_sectorHom]
  have a := (relativePairing nd M N).property.toHom_changeTarget
    (triangleEquivalence.{u,u+1} M N X v)
  rw [triangleEquivalence_spec] at a
  rw [← a]

theorem sectorHom_spec (t : Pairing M N X) :
    t.val.IsEquivalent (triangleProduct.{u,u+1} nd M N X (sectorHom nd t)) :=
  (sectorHom_eq_iff nd t _).mp rfl

theorem existsUnique_sectorHom (t : Pairing M N X) :
    ∃! v : M.product N ⟶ X, t.val.IsEquivalent (triangleProduct.{u,u+1} nd M N X v) :=
  ⟨_, sectorHom_spec nd t, fun v h => ((sectorHom_eq_iff nd t v).mpr h).symm⟩

@[simp] theorem sectorHom_trianglePairing (v : M.product N ⟶ X) :
    sectorHom nd (trianglePairing nd v) = v :=
  (sectorHom_eq_iff nd _ _).mpr
    (((trianglePairing nd v).property.toHom_eq_iff (trianglePairing nd v).property).mp rfl)

/-- The comparison on the center remembers the full balanced pairing. -/
theorem sectorHom_realizes (t : Pairing M N X) :
    letI := monoidal k C nd
    t.val.Realizes M.translation N.translation X.translation
      ((coherentTransport.{u,u+1} nd).mul M N ≪≫
        (transportFunctor.{u,u+1} k C).mapIso (asIso (sectorHom nd t))) := by
  let := monoidal k C nd
  have a := PositivePairing.realizes t.val
  have b := triangleProduct_realizes.{u,u+1} nd M N X (sectorHom nd t)
  rw [← (a.isEquivalent_iff b (hasInverse.{u,u+1} X)).mp (sectorHom_spec nd t)]
  exact a

variable {Q R Y : PicardModule k C}

/-- A balanced tetrahedron projects to an associative triangle square. -/
theorem sectorHom_square (t : Pairing M N X) (s : Pairing X Q Y)
    (v : Pairing N Q R) (w : Pairing M R Y) (i : BrauerPicard.Cell t.val s.val v.val w.val) :
    letI := monoidal k C nd
    sectorHom nd t ▷ Q ≫ sectorHom nd s =
      (α_ M N Q).hom ≫ M ◁ sectorHom nd v ≫ sectorHom nd w := by
  let := monoidal k C nd
  let := transportFunctor_faithful.{u,u+1} nd
  apply (coherentTransport.{u,u+1} nd).square_of_mul_assoc
  exact ((sectorHom_realizes nd t).reassociation_iff (sectorHom_realizes nd s)
    (sectorHom_realizes nd v) (sectorHom_realizes nd w) (hasInverse.{u,u+1} Y)).mp ⟨i.val,i.property⟩

/-- Conversely, each commuting square lifts to a balanced tetrahedron. -/
theorem nonempty_cell_iff_sectorHom (t : Pairing M N X) (s : Pairing X Q Y)
    (v : Pairing N Q R) (w : Pairing M R Y) :
    letI := monoidal k C nd
    Nonempty (BrauerPicard.Cell t.val s.val v.val w.val) ↔
      sectorHom nd t ▷ Q ≫ sectorHom nd s =
        (α_ M N Q).hom ≫ M ◁ sectorHom nd v ≫ sectorHom nd w := by
  let := monoidal k C nd
  refine ⟨fun ⟨i⟩ => sectorHom_square nd t s v w i, fun h => nonempty_subtype.mpr ?_⟩
  exact ((sectorHom_realizes nd t).reassociation_iff (sectorHom_realizes nd s)
    (sectorHom_realizes nd v) (sectorHom_realizes nd w) (hasInverse.{u,u+1} Y)).mpr
      ((coherentTransport.{u,u+1} nd).mul_assoc_of_square _ _ _ _ h)

/-- A change of all three edges is a balanced map precisely when the
multiplication square commutes for the boundary tensor product. -/
theorem isProductMap_iff_sectorHom (t : Pairing M N X) (u : Pairing M' N' X')
    (e : ModuleEquivalence C M.carrier M'.carrier)
    (d : ModuleEquivalence C N.carrier N'.carrier)
    (a : ModuleEquivalence C X.carrier X'.carrier) :
    letI := monoidal k C nd
    t.val.IsProductMap u.val (M.bimoduleEquivalence M' e) (N.bimoduleEquivalence N' d)
      (X.bimoduleEquivalence X' a) ↔
      sectorHom nd t ≫ ofEquivalence a = (ofEquivalence e ⊗ₘ ofEquivalence d) ≫ sectorHom nd u := by
  let := monoidal k C nd
  let b := ofEquivalence e ⊗ₘ ofEquivalence d
  obtain ⟨j,hj⟩ := ofEquivalence_surjective b
  have h := (tensorHom_iff_isProductMap.{u,u+1} nd e d j).mp hj.symm
  have q := ((relativePairing nd M N).property.isProductMap_iff
    (relativePairing nd M' N').property e d j).mp h
  rw [hj] at q
  refine (t.property.isProductMap_iff u.property e d a).trans ?_
  symm
  rw [← cancel_epi (relativePairing nd M N).property.toHom,
    relativePairing_sectorHom_assoc, ← Category.assoc, q, Category.assoc, relativePairing_sectorHom]

end CatLib.PicardModule
