/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 08:20:21 +08:00
-/
module

public import CatLib.FusionCategory.FiniteDual
public import CatLib.FusionCategory.DoubleDual
public import CatLib.FusionCategory.Center.Fusion
public import CatLib.TensorCategory.Module.LinearActionCenter
public import CatLib.TensorCategory.Module.RelativeCenterAdjoint
public import CatLib.TensorCategory.Module.DualEvaluationMono
public import CatLib.CategoryTheory.Monoidal.Duality.MapPairing

/-! # The fusion dual of a semisimple module category

Over an algebraically closed field of characteristic zero the category
`D = Fun_C(M,M)` is multifusion for finite semisimple `M`, and fusion when
`M` is nonzero and indecomposable. To split a monomorphism, first test it
pointwise with the rank-one functors `[s,−] ⊙ t`, then lift its ordinary
retraction through the relative center using the splitting of `𝟙 → I_C(𝟙)`.
See Etingof, Nikshych and Ostrik, *On fusion categories*, Theorem 2.18.
-/
@[expose] public section
noncomputable section
namespace CatLib.DualModuleCategory
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
set_option backward.isDefEq.respectTransparency false
attribute [local instance] endofunctorMonoidalCategory
universe u v w
variable (k : Type*) [Field k] {C : Type u} [Category.{v} C] [FusionCategory k C]
  {M : Type w} [Category.{v} M] [Abelian M] [Linear k M] [FiniteAbelianCategory k M]
  [MonoidalLeftAction C M] [LinearModuleCategory C M k] (ss : ∀ m : M, IsFiniteSemisimple m)
local notation "D" => DualModuleCategory C M k

include ss in
/-- A mono of module endofunctors is monic at each simple `s`: the test
`R_t(n) = [s,n] ⊙ t` detects the component because `𝟙 ↪ [s,s]` splits. -/
theorem mono_app_simple {P Q : D} (f : P ⟶ Q) [Mono f] (s : M) [Simple s] :
    Mono (f.unmop.hom.hom.app s) := by
  let h := ModuleInternalHom.fusionWitness (C := C) k s
  let H := ModuleInternalHom.moduleFunctor h
  let (m : M) : Projective m := projective_of_semisimple ss m
  let T : RightExactModuleFunctor C M C k := ⟨H, ⟨(exact_of_all_projective (ModuleInternalHom.functor h)).2,
    ModuleInternalHom.target_linear h k⟩⟩
  let := dualModuleCategoryRigid k C M ss
  let R := rankOne T s
  let := (tensorRightAdjunction (ᘁR) R).isRightAdjoint
  let : Mono (f ▷ rankOne T s) := (tensorRight R).map_mono f
  exact mono_app_of_rankOne T ((h s).identityRetract k (Simple.not_isZero s)) f s

variable [IsAlgClosed k]
local instance semisimpleDualActionPreservesColimits (X : C) : PreservesFiniteColimits (actionLeft M X) :=
  (actionLeft_exact X).2
local notation "J" => LinearAction.toCenter k C M

include ss in
/-- The underlying transformation of a monic module map is naturally split.
The ordinary retraction is determined by retractions at the simple objects. -/
theorem underlying_splitMono {P Q : D} (f : P ⟶ Q) [Mono f] : IsSplitMono ((J).map f).f := by
  let T := P.unmop.obj.toFunctor
  let U := Q.unmop.obj.toFunctor
  let : PreservesFiniteColimits T := P.unmop.property.1
  let : PreservesFiniteColimits U := Q.unmop.property.1
  let : T.Linear k := P.unmop.property.2
  let : U.Linear k := Q.unmop.property.2
  let := Abelian.hasFiniteBiproducts (C := M)
  let := preservesBinaryBiproducts_of_preservesBinaryCoproducts T
  let := preservesBinaryBiproducts_of_preservesBinaryCoproducts U
  let := T.additive_of_preservesBinaryBiproducts
  let := U.additive_of_preservesBinaryBiproducts
  let t : T ⟶ U := f.unmop.hom.hom
  let (m : M) : Projective m := projective_of_semisimple ss m
  let (i : SimpleClass M) : IsSplitMono (t.app i.rep) := by
    let : Mono (t.app i.rep) := mono_app_simple k ss f i.rep
    let b := t.app i.rep
    have ex := ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact b)
      (inferInstanceAs (Mono (t.app i.rep))) (inferInstanceAs (Epi (cokernel.π b)))
    exact IsSplitMono.mk' ⟨ex.splittingOfProjective.r, ex.splittingOfProjective.f_r⟩
  let := Semisimple.splitMono_of_simple_components k (split_of_isAlgClosed M k) ss T U t
  refine IsSplitMono.mk' ⟨ObjectProperty.homMk (retraction t).mop, ?_⟩
  exact (LinearAction.endofunctors k M).hom_ext (Quiver.Hom.unmop_inj (IsSplitMono.id t))

include ss in
/-- A splitting of `𝟙 → I_C(𝟙)` in the center makes every monomorphism in
the dual split as a module transformation. This criterion also works in
positive characteristic. -/
theorem splitMono_of_centerUnit
    [IsSplitMono ((FusionCategory.centralInductionAdjunction k C).unit.app (𝟙_ (Center C)))]
    {P Q : D} (f : P ⟶ Q) [Mono f] : IsSplitMono f := by
  let := dualModuleCategoryRigid k C M ss
  let (m : M) : (actionRight C m).Additive := Functor.additive_of_preserves_binary_products _
  let L := LinearAction.functor k M C
  let : L.IsRightAdjoint := LinearAction.isRightAdjoint k (split_of_isAlgClosed M k) ss
    (IsMultifusionCategory.semisimple (k := k))
  let i := FusionCategory.centralInductionAdjunction k C
  let : HasRightDual ((J).obj P) := { rightDual := (J).obj (Pᘁ), exact := mapExactPairing (J) P (Pᘁ) }
  let := underlying_splitMono k ss f
  let := RelativeCenter.splitMono_of_forget (Adjunction.ofIsRightAdjoint L) ((J).obj P) i ((J).map f)
  exact IsSplitMono.mk' ⟨(J).preimage (retraction ((J).map f)), (J).map_injective (by
    rw [CategoryTheory.Functor.map_comp, Functor.map_preimage, IsSplitMono.id, CategoryTheory.Functor.map_id])⟩

variable [CharZero k]

/-- For finite semisimple `M` over fusion `C`, the composition tensor makes
`Fun_C(M,M)` multifusion in characteristic zero. -/
@[instance_reducible] def multifusion : MultifusionCategory k D := by
  let := finiteMultitensor (C := C) k ss
  let := (finiteMultitensor (C := C) k ss).rigid
  let := FusionCategory.center k C
  let := (FusionCategory.center k C).rigid
  let i := FusionCategory.centralInductionAdjunction k C
  let := FusionCategory.projective k (𝟙_ (Center C))
  let := injective_of_projective (𝟙_ (Center C))
  let : IsSplitMono (i.unit.app (𝟙_ (Center C))) := IsSplitMono.mk'
    ⟨Injective.factorThru (𝟙 _) _, Injective.comp_factorThru ..⟩
  have sem (P : D) : IsFiniteSemisimple P := by
    apply semisimple_of_split_sequences _ (LocallyFinite.finite_length (k := k) P)
    intro S hs _
    let := hs.mono_f
    let := splitMono_of_centerUnit k ss S.f
    exact ⟨ShortComplex.Splitting.ofExactOfRetraction S hs.exact (retraction S.f) (IsSplitMono.id _) hs.epi_g⟩
  let := FiniteAbelianCategory.finite_simples (C := D) (k := k)
  let := IsMultifusionCategory.ofSemisimple k D sem
  exact MultifusionCategory.ofExisting k D

/-- For a nonzero indecomposable finite semisimple module category, the dual
`C*_M = Fun_C(M,M)` is fusion, with simple unit `Id_M` and tensor `F ∘ G`. -/
@[instance_reducible] def fusion [Nonempty (SimpleClass M)]
    (irr : IsIndecomposableSemisimpleAction (C := C) (M := M)) : FusionCategory k D := by
  let := multifusion (C := C) k ss
  let := (multifusion (C := C) k ss).rigid
  let eq := dualUnitEndEquiv k irr ss
  have scalar (r : k) : eq r = algebraMap k (End (𝟙_ D)) r := by simpa using eq.commutes r
  let : IsFusionCategory k D := {
    (inferInstance : IsMultifusionCategory k D) with
    unit_scalars := (funext scalar : (⇑eq) = _) ▸ eq.bijective }
  exact FusionCategory.ofExisting k D

end CatLib.DualModuleCategory
