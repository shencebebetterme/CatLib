/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.CategoryTheory.Preadditive.Projective.Preserves
public import CatLib.TensorCategory.Module.ActionDualAdjunction
public import CatLib.CategoryTheory.Monoidal.Duality.DualExactness
public import CatLib.TensorCategory.FiniteTensor
public import CatLib.TensorCategory.Module.ModuleFunctors

/-! # Projectives and injectives in exact module categories (§7.6) -/

@[expose] public section
noncomputable section
namespace CatLib

open CategoryTheory MonoidalCategory MonoidalLeftAction Limits
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false

variable {C M : Type*} [Category* C] [Abelian C] [MonoidalCategory C]
  [RigidCategory C] [MonoidalPreadditive C] [Category* M] [Abelian M] [MonoidalLeftAction C M]

omit [Abelian C] [MonoidalPreadditive C] [Abelian M] in
/-- The action in the module-category argument has both adjoints. -/
theorem actionLeft_exact (X : C) :
    PreservesFiniteLimits (actionLeft M X) ∧ PreservesFiniteColimits (actionLeft M X) := by
  let := (actionDualAdjunction M X (Xᘁ)).isRightAdjoint
  let := (actionDualAdjunction M (ᘁX) X).isLeftAdjoint
  exact ⟨inferInstance, inferInstance⟩

omit [Abelian C] [MonoidalPreadditive C] [Abelian M] in
/-- In a rigid category each translation preserves finite colimits.
Use this as a local instance when working with right exact module functors. -/
theorem actionLeft_preservesFiniteColimits (X : C) :
    PreservesFiniteColimits (actionLeft M X) :=
  (actionLeft_exact X).2

/-- A projective acting on a monomorphism in an exact module category produces
a split monomorphism, since the cokernel of its image is projective. -/
def projectiveActionSplitMono (h : IsExactModuleAction C M) (P : C) [hp : Projective P]
    {m n : M} (f : m ⟶ n) [mf : Mono f] : SplitMono ((actionLeft M P).map f) := by
  let := (actionLeft_exact (M := M) P).1
  let := (actionLeft_exact (M := M) P).2
  let S := ShortComplex.cokernelSequence f
  have hs : S.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact f) mf
    (inferInstanceAs (Epi (cokernel.π f)))
  let : Projective (S.map (actionLeft M P)).X₃ := h P hp S.X₃
  let sp := (hs.map_of_exact (actionLeft M P)).splittingOfProjective
  exact ⟨sp.r, sp.f_r⟩

omit [Abelian C] [MonoidalPreadditive C] in
/-- EGNO 7.6.3. In an exact module category a projective acting on any
object produces an injective. -/
theorem injective_projective_action (h : IsExactModuleAction C M) (P : C) [Projective P] (m : M) :
    Injective (P ⊙ₗ m) := by
  let := projective_dual P
  let adj := actionDualAdjunction M P (Pᘁ)
  constructor
  intro U V g f mono
  let sp := projectiveActionSplitMono h (Pᘁ) f
  let t := (adj.homEquiv U m).symm g
  refine ⟨adj.homEquiv V m (sp.retraction ≫ t), ?_⟩
  rw [← adj.homEquiv_naturality_left, ← Category.assoc, sp.id, Category.id_comp]
  exact Equiv.apply_symm_apply _ _

variable (k : Type*) [Field k] [Linear k C] [Linear k M] [IsMultitensorCategory k C]
  [LinearModuleCategory C M k] [EnoughProjectives C]

attribute [local instance 2000] RightRigidCategory.rightDual

include k in
/-- The unit embeds into the dual of any projective presenting it. -/
private theorem unit_subobject_projective : ∃ (P : C) (j : 𝟙_ C ⟶ P), Projective P ∧ Mono j := by
  let P := Projective.over (𝟙_ C)
  let p := Projective.π (𝟙_ C)
  let S := ShortComplex.kernelSequence p
  have hs : S.ShortExact := ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact p)
    (inferInstanceAs (Mono (kernel.ι p))) (inferInstanceAs (Epi (Projective.π _)))
  let e : (𝟙_ C)ᘁ ≅ 𝟙_ C := rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit
  have mon : Mono (pᘁ) := (rightDual_shortExact k S hs).mono_f
  exact ⟨Pᘁ, e.inv ≫ pᘁ, projective_dual P, mono_comp _ _⟩

include k in
/-- EGNO 7.6.4. Projectives and injectives coincide in an exact module category. -/
theorem exactModule_projective_iff_injective (h : IsExactModuleAction C M) (m : M) :
    Projective m ↔ Injective m := by
  let F := actionRight C m
  let : F.PreservesEpimorphisms := inferInstanceAs (actionRight C m).PreservesEpimorphisms
  let : F.PreservesMonomorphisms := inferInstanceAs (actionRight C m).PreservesMonomorphisms
  constructor
  · intro hm
    let P := Projective.over (𝟙_ C)
    let q := F.map (Projective.π (𝟙_ C)) ≫ (λₗ[C] m).hom
    let := injective_projective_action h P m
    let r : Retract m (P ⊙ₗ m) := ⟨Projective.factorThru (𝟙 _) q, q, Projective.factorThru_comp _ _⟩
    exact r.injective
  · intro hm
    obtain ⟨P, i, hp, hi⟩ := unit_subobject_projective (C := C) k
    let j := (λₗ[C] m).inv ≫ F.map i
    let := h P hp m
    let r : Retract m (P ⊙ₗ m) := ⟨j, Injective.factorThru (𝟙 _) j, Injective.comp_factorThru _ _⟩
    exact r.projective


omit [RigidCategory C] [MonoidalPreadditive C] [IsMultitensorCategory k C] [EnoughProjectives C] in
include k in
/-- Acting by an object mapping epimorphically to the tensor unit is faithful. -/
theorem faithful_action_of_epi_unit {P : C} (p : P ⟶ 𝟙_ C) [Epi p] : (actionLeft M P).Faithful where
  map_injective {U V} f g eq := by
    let e (n : M) := (actionRight C n).map p ≫ (λₗ[C] n).hom
    have epi (n : M) : Epi (e n) := epi_comp _ _
    have natural (t : U ⟶ V) : e U ≫ t = (actionLeft M P).map t ≫ e V := by
      change (p ⊵ₗ U ≫ (λₗ[C] U).hom) ≫ t = P ⊴ₗ t ≫ p ⊵ₗ V ≫ (λₗ[C] V).hom
      rw [Category.assoc, actionUnitIso_hom_naturality, action_exchange_assoc]
    exact (cancel_epi (e U)).1 ((natural f).trans (eq ▸ (natural g).symm))

variable {N : Type*} [Category* N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
  [LinearModuleCategory C N k]

omit [MonoidalPreadditive C] [IsMultitensorCategory k C] in
include k in
/-- EGNO 7.6.9. An additive module functor out of an exact module category preserves
short exact sequences. Acting by a projective presenting the unit both splits the
source sequence and reflects exactness in the target. -/
theorem additive_moduleFunctor_exact (h : IsExactModuleAction C M) (F : M ⥤ N)
    [F.Additive] [F.LeftLinear C] (S : ShortComplex M) (hs : S.ShortExact) :
    (S.map F).ShortExact := by
  let P := Projective.over (𝟙_ C)
  let L := actionLeft M P
  let R := actionLeft N P
  let : R.Faithful := faithful_action_of_epi_unit (M := N) k (Projective.π (𝟙_ C))
  let : PreservesFiniteLimits L := (actionLeft_exact P).1
  let : PreservesFiniteColimits L := (actionLeft_exact P).2
  let := h P (inferInstanceAs (Projective (Projective.over (𝟙_ C)))) S.X₃
  let proj : Projective (S.map L).X₃ := this
  let sp := (hs.map_of_exact L).splittingOfProjective
  let e : F ⋙ R ≅ L ⋙ F := NatIso.ofComponents (fun n => Functor.LeftLinear.μₗIso F P n)
    (fun f => Functor.LaxLeftLinear.μₗ_naturality_right F P f)
  apply ShortExact.reflects_shortExact_of_faithful R
  exact (ShortComplex.shortExact_iff_of_iso (S.mapNatIso e)).2 (sp.map F).shortExact
omit [RigidCategory C] [MonoidalPreadditive C] [IsMultitensorCategory k C]
  [LinearModuleCategory C N k] [Abelian N] [Linear k N] in
include k in
/-- EGNO 7.11.5. A module functor into an exact module category preserves
projectives. A projective in the source splits off the action of a projective
presenting the tensor unit. The proof also applies beyond the finite categories of §7.11. -/
theorem moduleFunctor_preservesProjectives (hN : IsExactModuleAction C N)
    (F : ModuleFunctor C M N) : F.toFunctor.PreservesProjectiveObjects where
  projective_obj {m} hm := by
    let P := Projective.over (𝟙_ C)
    let q := (actionRight C m).map (Projective.π (𝟙_ C)) ≫ (λₗ[C] m).hom
    have epi : Epi q := epi_comp _ _
    let r : Retract m (P ⊙ₗ m) :=
      ⟨Projective.factorThru (𝟙 _) q, q, Projective.factorThru_comp _ _⟩
    let := Projective.of_iso (Functor.LeftLinear.μₗIso F.toFunctor P m)
      (hN P (inferInstanceAs (Projective (Projective.over _))) (F.toFunctor.obj m))
    exact (r.map F.toFunctor).projective

end CatLib
