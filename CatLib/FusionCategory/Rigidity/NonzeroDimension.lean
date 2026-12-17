/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:14:25 +08:00
-/
module

public import CatLib.FusionCategory.Rigidity.Recoupling
public import CatLib.FusionCategory.Center.Maschke

/-! # Third cohomology and infinitesimal rigidity in positive characteristic

The dimension hypothesis in EGNO 9.16.1 gives a semisimple center.
Thus the unit of central induction splits and the averaging proof
applies without a characteristic-zero assumption.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory FusionCenter DavydovYetter
attribute [local instance] Abelian.hasFiniteBiproducts centerRigid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

section Fusion
variable {k C : Type*} [Field k] [IsAlgClosed k] [Category* C] [FusionCategory k C]

theorem DavydovYetter.HasSplitCentralUnit.of_dimension_ne_zero
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (hn : categoricalDimOfIso k s ≠ 0) : HasSplitCentralUnit k C := by
  let := fusion_of_dimension_ne_zero k s hn
  let Z := 𝟙_ (Center C)
  let := projective_of_semisimple (IsMultifusionCategory.semisimple (k := k)) Z
  let : Injective Z := injective_of_projective Z
  let : Injective ((𝟭 (Center C)).obj Z) := inferInstanceAs (Injective Z)
  exact ⟨IsSplitMono.mk' ⟨Injective.factorThru (𝟙 _) _, Injective.comp_factorThru ..⟩⟩

theorem DavydovYetter.subsingleton_H3_of_dimension_ne_zero
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (hn : categoricalDimOfIso k s ≠ 0) : Subsingleton (H3 C k) := by
  let := HasSplitCentralUnit.of_dimension_ne_zero s hn
  exact subsingleton_H3 k C

end Fusion

private theorem third_of_dimension_ne_zero {k : Type} [Field k] [IsAlgClosed k]
    (C : Type*) [Category* C] [Abelian C] [Linear k C] [MonoidalCategory C]
    [RigidCategory C] [MonoidalPreadditive C] [IsFusionCategory k C]
    (s : ∀ i : SimpleClass C, i.rep ≅ (doubleDual C).obj i.rep)
    (hn : categoricalDimOfIso k s ≠ 0) : Subsingleton (H3 C k) := by
  let := FusionCategory.ofExisting k C
  exact subsingleton_H3_of_dimension_ne_zero (C := C) (k := k) s hn

namespace FusionMultiplicity.Rules.Recoupling
variable {I M k : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : Rules I M} [Field k] [IsAlgClosed k] (A : N.Recoupling k) [RigidCategory A.Space]

theorem infinitesimallyRigid_of_dimension_ne_zero
    (s : ∀ i : SimpleClass A.Space, i.rep ≅ (doubleDual A.Space).obj i.rep)
    (hn : categoricalDimOfIso k s ≠ 0) : A.InfinitesimallyRigid := by
  let := third_of_dimension_ne_zero (k := k) A.Space s hn
  exact A.infinitesimallyRigid_of_subsingleton_H3

end FusionMultiplicity.Rules.Recoupling
end CatLib
