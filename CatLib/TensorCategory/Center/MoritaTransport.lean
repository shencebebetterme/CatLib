/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 16:18:01 +08:00
-/
module

public import CatLib.TensorCategory.Center.PrescribedMorita
public import CatLib.CategoryTheory.Monoidal.CenterOppositeTransport

/-! # Recovery by the two central translations of a Morita equivalence -/

@[expose] public section
noncomputable section
namespace CatLib.CentralEnd
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open DualModuleCategory MonoidallyIsomorphic
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600
set_option synthInstance.maxSize 4096
universe u v
variable {k : Type*} [Field k] [IsAlgClosed k] {B : Type*} [Category* B] [FiniteTensorCategory k B]
    {C : Type u} [Category.{v} C] [FiniteTensorCategory k C]
    (E : LinearBraidedEquivalence k (Center C) (Center B))
set_option backward.isDefEq.respectTransparency false

open scoped Classical

section
variable {M : Type*} [Category* M] [Abelian M] [Linear k M]
    [MonoidalLeftAction C M] [LinearModuleCategory C M k]
local instance exactTranslation (X : C) : PreservesFiniteColimits (actionLeft M X) :=
  (actionLeft_exact X).2
local notation "J" => centerAction C M k

omit [IsAlgClosed k] in
/-- Compare the two routes to the center of the module dual. -/
theorem recover_action (hf : IsFaithfulModuleCategory C M)
    (P : B ≌ (DualModuleCategory C M k)ᴹᵒᵖ) [P.functor.Monoidal] [P.functor.Additive]
    [P.functor.Linear k]
    (w : (E.symm.trans (moduleCenterEquivalence k hf)).Isomorphic
      (FusionCenter.linearMapEquivalence P.functor)) :
    ∃ e : MoritaDualEquivalence (C := C) (D := B) k M,
      MonoidallyIsomorphic (J) ((E.equiv.functor ⋙ CenterOpposite.functor B) ⋙
        FusionCenter.mapEquivalence e.equiv.functor) := by
  let e := MoritaDualEquivalence.ofReverse (C := C) (M := M) k P
  let T := CenterOpposite.functor (DualModuleCategory C M k)
  let R := FusionCenter.mapEquivalence e.equiv.functor
  let O := CenterOpposite.functor B
  let := E.equiv.inverseMonoidal
  have t : MonoidallyIsomorphic (E.equiv.inverse ⋙ J) (O ⋙ R) := by
    apply MonoidallyIsomorphic.cancel T
    have v : MonoidallyIsomorphic (E.equiv.inverse ⋙ (J) ⋙ T)
        (FusionCenter.mapEquivalence P.functor) := w
    exact (assoc _ _ _).trans (v.trans (FusionCenter.opposite_transport P).symm)
  have l : MonoidallyIsomorphic (𝟭 (Center C) ⋙ J) (J) :=
    ⟨(J).leftUnitor, inferInstanceAs (NatTrans.IsMonoidal (J).leftUnitor.hom)⟩
  exact ⟨e,l.symm.trans (((unit E.equiv).whiskerRight (J)).trans
    ((assoc _ _ _).trans ((t.whiskerLeft E.equiv.functor).trans (assoc _ _ _).symm)))⟩

end

end CatLib.CentralEnd
