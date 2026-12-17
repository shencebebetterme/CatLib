/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-15 13:26:03 +08:00
-/
module

public import CatLib.FusionCategory.Center.MixedOverlap
public import CatLib.FusionCategory.Center.ActionCharacter

/-! # Regular character of a mixed category

Equal central columns imply that the mixed category and the regular
module of the reverse dual have the same character. This conclusion
does not require a decomposition of the complexified fusion algebra.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionCenter.ActionProjection

open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction Limits
open DualModuleCategory
open scoped MonoidalLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096
attribute [local instance] centerRigid fusionCategory_center

variable (k : Type*) [Field k] [IsAlgClosed k] [CharZero k]

private theorem extend_vacuum {C B L : Type*} [Category* C] [FusionCategory k C]
    [Category* B] [FusionCategory k B] [Category* L] [FusionCategory k L]
    (F : Center C ⥤ B) (G : Center C ⥤ L) [F.Additive] [G.Additive]
    (eq : ∀ b : SimpleClass (Center C),
      Module.finrank k (𝟙_ B ⟶ F.obj b.rep) = Module.finrank k (𝟙_ L ⟶ G.obj b.rep))
    (Z : Center C) : Module.finrank k (𝟙_ B ⟶ F.obj Z) = Module.finrank k (𝟙_ L ⟶ G.obj Z) := by
  let := SimpleClass.fintype k (Center C)
  rw [hom_finrank_image k F, hom_finrank_image k G]
  simp_rw [eq]

universe u v w z
variable {C : Type u} [Category.{v} C] [FusionCategory k C]
    {M : Type w} [Category.{v} M] [Abelian M] [Linear k M] [MonoidalLeftAction C M]
    [LinearModuleCategory C M k] [FiniteAbelianCategory k M]
    {N : Type z} [Category.{v} N] [Abelian N] [Linear k N] [MonoidalLeftAction C N]
    [LinearModuleCategory C N k] [FiniteAbelianCategory k N]

local notation "D" => (DualModuleCategory C M k)ᴹᵒᵖ
local notation "K" => RightExactModuleFunctor C M N k
local notation "L" => RightExactModuleFunctor C M M k
local instance tracePreservesM (X : C) : PreservesFiniteColimits (actionLeft M X) := (actionLeft_exact X).2
local instance tracePreservesN (X : C) : PreservesFiniteColimits (actionLeft N X) := (actionLeft_exact X).2

omit [IsAlgClosed k] [CharZero k] [FiniteAbelianCategory k M] in
private theorem regular_comparison [Fintype (SimpleClass L)] [Fintype (SimpleClass D)] (P : D) :
    ∑ i : SimpleClass L, Module.finrank k (i.rep ⟶ P ⊙ₗ i.rep) =
      ∑ j : SimpleClass D, Module.finrank k (j.rep ⟶ P ⊗ j.rep) := by
  let E := mopMopEquivalence L
  let : E.functor.Additive := { map_add := by intros; rfl }
  let : E.functor.Linear k := { map_smul _ _ := rfl }
  let e := SimpleClass.equivOfEquivalence E
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  let a := SimpleClass.mapRepIso E.functor i
  let u := Linear.homCongr k a ((actionLeft L P).mapIso a)
  let q := LinearEquiv.ofBijective (E.functor.mapLinearMap k (X := i.rep) (Y := P ⊗ i.rep))
    (E.fullyFaithfulFunctor.map_bijective _ _)
  exact (u ≪≫ₗ q.symm).finrank_eq

/-- When the central columns agree, the precomposition action of every
object has the same trace as left multiplication in the reverse dual. -/
theorem mixed_character [Nonempty (SimpleClass M)] [Nonempty (SimpleClass N)]
    [Fintype (SimpleClass K)] [Fintype (SimpleClass D)]
    (sm : ∀ m : M, IsFiniteSemisimple m) (sn : ∀ n : N, IsFiniteSemisimple n)
    (im : IsIndecomposableSemisimpleAction (C := C) (M := M))
    (inn : IsIndecomposableSemisimpleAction (C := C) (M := N))
    (vacuum : ∀ b : SimpleClass (Center C),
      Module.finrank k (𝟙_ (DualModuleCategory C N k) ⟶ centralActionObj (M := N) k b.rep) =
      Module.finrank k (𝟙_ (DualModuleCategory C M k) ⟶ centralActionObj (M := M) k b.rep))
    (P : D) : ∑ i : SimpleClass K, Module.finrank k (i.rep ⟶ P ⊙ₗ i.rep) =
      ∑ j : SimpleClass D, Module.finrank k (j.rep ⟶ P ⊗ j.rep) := by
  let m := Classical.arbitrary (SimpleClass M)
  have faithful := faithful_of_nonzero k (C := C) (M := M) ⟨m.rep, Simple.not_isZero m.rep⟩
  have em : IsExactModuleAction C M := fun _ _ _ => projective_of_semisimple sm _
  have en : IsExactModuleAction C N := fun _ _ _ => projective_of_semisimple sn _
  let := fusion k sm im
  let := (fusion k sm im).rigid
  let := fusion k sn inn
  let := (fusion k sn inn).rigid
  let d := FusionCategory.reverseTensor (k := k) (C := DualModuleCategory C M k)
  let := d.rigid
  let := RightExactModuleFunctor.abelian k C M N
  let := RightExactModuleFunctor.abelian k C M M
  let := RightExactModuleFunctor.finiteAbelian k C M N
  let := RightExactModuleFunctor.finiteAbelian k C M M
  let := SimpleClass.fintype k L
  let := precompositionLinearModuleCategory k em en
  let := precompositionLinearModuleCategory k em em
  let : Projective (𝟙_ D) := FusionCategory.projective k _
  have sk := (precompositionExact k em en).semisimple k
  have sl := (precompositionExact k em em).semisimple k
  let (m : M) : (actionRight C m).Additive := Functor.additive_of_preserves_binary_products _
  let (n : N) : (actionRight C n).Additive := Functor.additive_of_preserves_binary_products _
  let := centerActionIsEquivalenceOfFaithful k faithful
  let J := centerAction C M k ⋙ CenterOpposite.functor (DualModuleCategory C M k)
  let U := centralInductionObj k P
  let Z := J.asEquivalence.inverse.obj U
  let i : J.obj Z ≅ U := J.asEquivalence.counitIso.app U
  let (A : D) : PreservesFiniteColimits (actionLeft K A) := (actionLeft_exact A).2
  let (A : D) : PreservesFiniteColimits (actionLeft L A) := (actionLeft_exact A).2
  let F := centerAction D K k ⋙ Center.forget (DualModuleCategory D K k)
  let G := centerAction D L k ⋙ Center.forget (DualModuleCategory D L k)
  let p := moritaVacuumEquiv k em en faithful Z ≪≫ₗ
    Linear.homCongr k (Iso.refl (𝟙_ (DualModuleCategory D K k))) (F.mapIso i)
  let q := moritaVacuumEquiv k em em faithful Z ≪≫ₗ
    Linear.homCongr k (Iso.refl (𝟙_ (DualModuleCategory D L k))) (G.mapIso i)
  have r := extend_vacuum k
    (centerAction C N k ⋙ Center.forget (DualModuleCategory C N k))
    (centerAction C M k ⋙ Center.forget (DualModuleCategory C M k)) vacuum Z
  exact (action_character k P sk).symm.trans <| p.finrank_eq.symm.trans <| r.trans <|
    q.finrank_eq.trans <| (action_character k P sl).trans (regular_comparison k P)

end CatLib.FusionCenter.ActionProjection
